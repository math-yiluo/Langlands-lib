import Langlands.LinearAlgebra.FiniteRankTensorTrace

/-! # Trace of one insertion in a mixed tensor product -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct Classical

namespace Langlands.Stabilization.Local.TensorInsertion

universe u v

/-- On a pure tensor, sum over replacement of one ordinary operator by
the corresponding insertion. -/
def insert {I : Type} [Fintype I] {E : I → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    (A B : ∀ i, finiteRankEnd (E i)) (x : ∀ i, E i) : ⨂[ℂ] i, E i :=
  ∑ i, PiTensorProduct.tprod ℂ (fun k => if k = i then (B k).val (x k) else (A k).val (x k))

/-- A mixed action on an embedded tensor subspace determines the ambient
trace when the image lies in that subspace. Split the insertions according
to the two groups of places. -/
def Statement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {E : I ⊕ J → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (A B : ∀ i, finiteRankEnd (E i)) (e : (⨂[ℂ] i, E i) →ₗ[ℂ] V),
    Function.Injective e → ∀ (T : finiteRankEnd V) (z : ℂ),
    T.val.range ≤ e.range →
    (∀ x, T.val (e (PiTensorProduct.tprod ℂ x)) = z • e (insert A B x)) →
    let a := fun i => FiniteRankEnd.trace (A i)
    let b := fun i => FiniteRankEnd.trace (B i)
    FiniteRankEnd.trace T = z *
      ((∑ i : I, b (.inl i) * ∏ k ∈ Finset.univ.erase i, a (.inl k)) *
        (∏ j : J, a (.inr j)) +
       (∏ i : I, a (.inl i)) *
        ∑ j : J, ∏ k : J, if k = j then b (.inr k) else a (.inr k))

#check insert
#check Statement

end Langlands.Stabilization.Local.TensorInsertion
