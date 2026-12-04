Require Import List.
Import ListNotations.
Require Import Logic.FunctionalExtensionality.

Inductive unop := OSucc | OPred.
Inductive binop := OPlus | OMult.
Inductive exp :=
| ENat : nat -> exp
| EUnOp : unop -> exp -> exp
| EBinOp : binop -> exp -> exp -> exp.

(*Exercise 4.1*)

Definition eval_unop (o : unop) (n : nat) : nat :=
  match o with
  | OSucc => S n
  | OPred => pred n
  end.

Definition eval_binop (o : binop) (n1 : nat) (n2 : nat) :=
  match o with
  | OPlus => n2 + n1
  | OMult => n2 * n1
  end.

Fixpoint eval (e : exp) : nat :=
  match e with
  | ENat n => n
  | EUnOp o e =>
    eval_unop o (eval e)
  | EBinOp o e1 e2 =>
    eval_binop o (eval e2) (eval e1)
  end.

(*Exercise 4.2*)

Definition example_1 :=
  EBinOp OPlus (
    EUnOp OSucc(ENat 5)
  )(
    EUnOp OPred(ENat 16)
  ).

Example eval_test_1 :
  eval example_1 = 21.
Proof. reflexivity. Qed.

Definition example_2 :=
  EBinOp OMult (
    EUnOp OPred(ENat 13)
  )(
    EUnOp OSucc(ENat 3)
  ).

Example eval_test_2 :
  eval example_2 = 48.
Proof. reflexivity. Qed.

(*Exercise 4.3*)

Inductive instruction :=
| IPush : nat -> instruction
| IUnOp : unop -> instruction
| IBinOp : binop -> instruction.

Fixpoint compile (e : exp) : list instruction :=
  match e with
  | ENat n => [IPush n]
  | EUnOp o e => (compile e) ++ [IUnOp o]
  | EBinOp o e1 e2 => (compile e1) ++ (compile e2) ++ [IBinOp o]
  end.

(*Exercise 4.4*)

Fixpoint run (stk : list nat) (instrs : list instruction) : list nat :=
  match instrs with
  | [] => stk
  | (IPush n) :: instrs' => run (n :: stk) instrs'
  | (IUnOp op) :: instrs' =>
    match stk with
    | n :: stk' => run ((eval_unop op n) :: stk') instrs'
    | _ => []
    end
  | (IBinOp op) :: instrs' =>
    match stk with
    | n1 :: n2 :: stk' => run ((eval_binop op n1 n2) :: stk') instrs'
    | _ => []
    end
  end.

Definition vm (instrs : list instruction): option nat :=
  match (run [] instrs) with
  | n :: nil => Some n
  | _ => None
  end.

(*Exercise 4.5*)

Definition example_1_compiled := compile example_1.

Definition example_2_compiled := compile example_2.

Example vm_test_1 :
  vm example_1_compiled = Some 21.
Proof. reflexivity. Qed.

Example vm_test_2 :
  vm example_2_compiled = Some 48.
Proof. reflexivity. Qed.

Example vm_test_3 :
  vm [IBinOp OPlus; IPush 10] = None.
Proof. reflexivity. Qed.

Example vm_test_4 :
  vm [IUnOp OSucc] = None.
Proof. reflexivity. Qed.

(*Exercise 4.6*)

Lemma run_step : forall e instrs' stk,
  run stk (compile e ++ instrs') = run ((eval e) :: stk) instrs'.
Proof.
  intros e. induction e; intros; try reflexivity;
  simpl; repeat rewrite <- app_assoc; [rewrite IHe | rewrite IHe1, IHe2]; reflexivity.
Qed.

Lemma run_step_single : forall e stk,
  run stk (compile e) = run ((eval e) :: stk) [].
Proof.
  intros. replace (compile e) with (compile e ++ []).
  now rewrite run_step.
  now rewrite app_nil_r.
Qed.

Lemma vm_correct : forall e, vm (compile e) = Some (eval e).
Proof.
  intros. unfold vm. now rewrite run_step_single.
Qed.

(* Exercise 4.7 *)

Fixpoint assemble (stk : list exp) (instrs : list instruction) : list exp :=
  match instrs with
  | [] => stk
  | (IPush n)::instrs' => assemble ((ENat n)::stk) instrs'
  | (IUnOp op)::instrs' =>
    match stk with
    | n :: stk' => assemble ((EUnOp op n) :: stk') instrs'
    | _ => []
    end
  | (IBinOp op)::instrs' => match stk with
    | n1 :: n2 :: stk' => assemble ((EBinOp op n2 n1) :: stk') instrs'
    | _ => []
    end
  end.

Definition decompile (instrs : list instruction) : option exp :=
  match (assemble [] instrs) with
  | e :: nil => Some e
  | _ => None
  end.

(* Exercise 4.8 *)

Lemma assemble_step : forall e instrs' stk,
  assemble stk (compile e ++ instrs') = assemble (e :: stk) instrs'.
Proof.
  intros e. induction e; intros; try reflexivity;
  simpl; repeat rewrite <- app_assoc; [rewrite IHe | rewrite IHe1, IHe2]; reflexivity.
Qed.

Lemma assemble_step_single : forall e stk,
  assemble stk (compile e) = assemble (e :: stk) [].
Proof.
  intros. replace (compile e) with (compile e ++ []).
  now rewrite assemble_step.
  now rewrite app_nil_r.
Qed.

Lemma decompile_correct : forall e, decompile (compile e) = Some e.
Proof.
  intros. unfold decompile. now rewrite assemble_step_single.
Qed.

(*Exercise 4.9*)

(*Compile_decompile*)

Lemma map_concat {T1 T2 : Type}: forall (f : T1 -> T2) a b,
  map f (a ++ [b]) = (map f a) ++ [f b].
Proof.
  intros. induction a; [|simpl; rewrite IHa]; reflexivity.
Qed.

Lemma assemble_singleton : forall e stk ins,
assemble stk ins = [e] -> compile e = concat (map compile (rev stk)) ++ ins.
Proof.
  intros. generalize dependent stk. induction ins; intros. {
    do 2 (destruct stk; try discriminate).
    injection H as H'. subst.
    simpl. repeat rewrite app_nil_r. reflexivity.
  } {
    destruct a;
    [|
      destruct stk; try discriminate |
      destruct stk; try discriminate; destruct stk; try discriminate
    ];
    apply IHins in H;
    simpl in H; rewrite map_concat in H; rewrite concat_app in H; simpl in H;
    [|
      rewrite app_nil_r in H; rewrite <- app_assoc in H..
    ];
    repeat (rewrite <- app_assoc in H);
    [|
      simpl; repeat (rewrite map_concat, concat_app);
      simpl; repeat(rewrite app_nil_r, <- app_assoc)..
    ];
    assumption.
  }
Qed.

Lemma compile_decompile : forall ins e,
decompile ins = Some e -> compile e = ins.
Proof.
  intros.
  unfold decompile in H.
  destruct assemble eqn:Eass; try discriminate.
  destruct l; try discriminate.
  injection H as H'. subst.
  induction e;
  apply assemble_singleton in Eass; assumption.
Qed.

(*Abstraction*)

Class Operations (T : Type) := {
  apply_const : nat -> T ;
  apply_unop : unop -> T -> T ;
  apply_binop : binop -> T -> T -> T ;
}.

Fixpoint exec {T} `{Operations T} (stk : list T) (instrs : list instruction) : list T :=
  match instrs with
    | [] => stk
    | (IPush n) :: instrs' => exec ((apply_const n) :: stk) instrs'
    | (IUnOp op) :: instrs' =>
      match stk with
      | n :: stk' => exec ((apply_unop op n) :: stk') instrs'
      | _ => []
      end
    | (IBinOp op) :: instrs' =>
      match stk with
      | n1 :: n2 :: stk' => exec ((apply_binop op n1 n2) :: stk') instrs'
      | _ => []
      end
    end.

Class Normalize (T : Type) := {
  normalize : exp -> T
}.

Definition step_def {T} `{Normalize T} `{Operations T} := forall e instrs' stk,
  exec stk (compile e ++ instrs') = exec ((normalize e) :: stk) instrs'.

Class Step (T : Type) `{Normalize T} `{Operations T} : Type := {
  step : step_def
}.

Ltac step_proof :=
  intros e; induction e as [ n | u e IHe | b e1 IHe1 e2 IHe2]; intros;
  try reflexivity; simpl; repeat rewrite <- app_assoc;
  [rewrite IHe | rewrite IHe1, IHe2]; reflexivity.

Instance nat_ops : Operations nat := {|
  apply_const n := n ;
  apply_unop op n := eval_unop op n ;
  apply_binop op n1 n2 := eval_binop op n1 n2 ;
|}.
Instance nat_norm : Normalize nat := {|
  normalize := eval
|}.
Instance nat_step : Step nat.
Proof. constructor. step_proof. Defined.

Instance exp_ops : Operations exp := {
  apply_const n := ENat n ;
  apply_unop op n := EUnOp op n ;
  apply_binop op n1 n2 := EBinOp op n2 n1 ;
}.
Instance exp_norm : Normalize exp := {
  normalize e := e ;
}.
Instance exp_step : Step exp.
Proof. constructor. step_proof. Defined.


Definition interpret {T} `{Normalize T} `{Operations T} (instrs : list instruction) : option T :=
  match (exec [] instrs) with
  | x :: nil => Some x
  | _ => None
  end.

Lemma step_single {T} `{Step T} : forall e stk,
  exec stk (compile e) = exec ((normalize e) :: stk) [].
Proof.
  intros. replace (compile e) with (compile e ++ []).
  now rewrite step.
  now rewrite app_nil_r.
Qed.

Lemma interpret_correct : forall e, interpret (compile e) = Some (normalize e).
Proof.
  intros. unfold interpret. now rewrite step_single.
Qed.


Definition vm' := @interpret nat _ _.
Definition decompile' := @interpret exp _ _.

Compute (vm' example_2_compiled).
Compute (decompile' example_2_compiled).


Lemma exec_nat_is_run : forall instrs stk,
  @exec nat _ stk instrs = run stk instrs.
Proof.
  induction instrs; try reflexivity.
  intros. destruct a. {
    simpl. apply IHinstrs.
  } {
    destruct stk; try reflexivity.
    simpl. apply IHinstrs.
  } {
    destruct stk; try reflexivity.
    destruct stk; try reflexivity.
    simpl. apply IHinstrs.
  }
Qed.

Lemma vm'_is_vm : vm' = vm.
Proof.
  apply functional_extensionality.
  intros. unfold vm, vm', interpret.
  rewrite exec_nat_is_run. reflexivity.
Qed.


Lemma exec_exp_is_assmeble : forall instrs stk,
  @exec exp _ stk instrs = assemble stk instrs.
Proof.
  induction instrs; try reflexivity.
  intros. destruct a. {
    simpl. apply IHinstrs.
  } {
    destruct stk; try reflexivity.
    simpl. apply IHinstrs.
  } {
    destruct stk; try reflexivity.
    destruct stk; try reflexivity.
    simpl. apply IHinstrs.
  }
Qed.

Lemma decompile'_is_decompile : decompile' = decompile.
  apply functional_extensionality.
  intros. unfold decompile, decompile', interpret.
  rewrite exec_exp_is_assmeble. reflexivity.
Qed.
