import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Subgroup

/-! # Vanishing from three equal maps of bounded exponent -/

namespace Langlands.Stabilization.Ordinary.Local

universe u v

/-- The last step of Arthur III Lemma 8.1 in additive coordinates, requiring
only equality and bounded exponent for the three images modulo the closure. -/
def ThreePlaceExponentStatement : Prop :=
  ∀ (T : Type u) (R : Type v) [AddCommGroup T] [AddCommGroup R]
    [TopologicalSpace T] [TopologicalSpace R] [IsTopologicalAddGroup T] [IsTopologicalAddGroup R]
    (S : AddSubgroup (T × T × T × R)) (N : ℕ), 0 < N →
    (∀ t : T, (t, -t, 0, 0) ∈ S.topologicalClosure) →
    (∀ t : T, (t, 0, -t, 0) ∈ S.topologicalClosure) →
    (∀ t : T, (N • t, 0, 0, 0) ∈ S.topologicalClosure) →
    ∀ (A : Set T) (B : Set R), IsOpen A → Dense A → (∀ x ∈ A, -x ∈ A) → IsOpen B →
      (∃ p ∈ S.topologicalClosure, p.2.2.2 ∈ B) →
      ∀ (e : T → ℂ) (c : R → ℂ), ContinuousOn e A → ContinuousOn c B →
        (∀ x ∈ A, e x + e (-x) = 0) →
        (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ r ∈ B,
          (x, y, z, r) ∈ S → e x + e y + e z + c r = 0) →
        ∀ x ∈ A, e x = 0

end Langlands.Stabilization.Ordinary.Local
