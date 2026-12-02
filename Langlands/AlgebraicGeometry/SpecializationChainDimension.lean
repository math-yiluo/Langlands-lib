import Mathlib.Topology.KrullDimension
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Specialization chains and topological Krull dimension -/

open Topology TopologicalSpace AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.SpecializationChain

variable {X : Type*} [TopologicalSpace X]

/-- A chain of `m + 1` points of a `T₀` space, each a proper generization of the previous one,
bounds the topological Krull dimension from below by `m`. -/
theorem le_topologicalKrullDim_of_chain [T0Space X] {m : ℕ} (x : Fin (m + 1) → X)
    (hspec : ∀ i : Fin m, x i.succ ⤳ x i.castSucc)
    (hne : ∀ i : Fin m, x i.succ ≠ x i.castSucc) :
    (m : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  have hle := Order.le_krullDim_iff (α := IrreducibleCloseds X) (n := m)
  refine hle.mpr ⟨⟨m, fun i => ⟨closure {x i}, isIrreducible_singleton.closure,
    isClosed_closure⟩, fun i => ?_⟩, rfl⟩
  refine lt_of_le_of_ne (α := IrreducibleCloseds X) ?_ ?_
  · change closure {x i.castSucc} ⊆ closure {x i.succ}
    exact specializes_iff_closure_subset.mp (hspec i)
  · intro h
    have h' : closure ({x i.succ} : Set X) ⊆ closure {x i.castSucc} := by
      have h2 : closure ({x i.castSucc} : Set X) = closure {x i.succ} :=
        congrArg (fun Z : IrreducibleCloseds X => (Z : Set X)) h
      exact h2 ▸ subset_rfl
    exact hne i ((hspec i).antisymm (specializes_iff_closure_subset.mpr h')).eq

/-- The same bound for a subset: a chain of points of `s` gives a lower bound for the
topological Krull dimension of `s` with the subspace topology. -/
theorem le_topologicalKrullDim_subset_of_chain [T0Space X] {s : Set X} {m : ℕ}
    (x : Fin (m + 1) → X) (hx : ∀ i, x i ∈ s)
    (hspec : ∀ i : Fin m, x i.succ ⤳ x i.castSucc)
    (hne : ∀ i : Fin m, x i.succ ≠ x i.castSucc) :
    (m : WithBot ℕ∞) ≤ topologicalKrullDim s := by
  refine le_topologicalKrullDim_of_chain (fun i => (⟨x i, hx i⟩ : s)) (fun i => ?_) (fun i h => ?_)
  · exact IsInducing.subtypeVal.specializes_iff.mp (hspec i)
  · exact hne i (congrArg Subtype.val h)

/-- A locally quasi-finite morphism identifies no two distinct points related by
specialization. -/
theorem eq_of_specializes_of_apply_eq {Y Z : Scheme} (f : Y ⟶ Z) [LocallyQuasiFinite f]
    {a b : Y} (hab : a ⤳ b) (h : f a = f b) : a = b :=
  (f.isDiscrete_preimage_singleton (f b)).eq_of_specializes hab h rfl

end Langlands.AlgebraicGeometry.SpecializationChain
