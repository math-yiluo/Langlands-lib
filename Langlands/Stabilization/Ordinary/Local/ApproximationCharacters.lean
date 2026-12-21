import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Subgroup

/-! # Characters of the closure quotient in torus approximation -/

open scoped RestrictedProduct

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

/-- Restriction and extension of characters under Arthur III (8.1).
`X` is the product at the chosen finite set of places, `Y` the restricted
product elsewhere, and `D` the diagonal subgroup. -/
def ApproximationCharactersStatement : Prop :=
  ∀ (X : Type u) [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]
    (ι : Type v) [DecidableEq ι] (G : ι → Type w) [∀ i, CommGroup (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (K : ∀ i, Subgroup (G i)), (∀ i, IsOpen (K i : Set (G i))) →
    let Y := Πʳ i, [G i, K i]
    ∀ (D : Subgroup (X × Y)) (W : Set ι),
      (∀ y : Y, ∃ d ∈ D, ∀ i, y i / d.2 i ∈ K i) →
      let B : Subgroup Y := ⨅ i : W, (K i).comap (RestrictedProduct.evalMonoidHom G i)
      let S := (D ⊓ B.comap (MonoidHom.snd X Y)).map (MonoidHom.fst X Y)
      let Q := X ⧸ S.topologicalClosure
      let q := QuotientGroup.mk' S.topologicalClosure
      let admissible := fun φ : (X × Y) →ₜ* ℂˣ =>
        (∀ d ∈ D, φ d = 1) ∧ (∀ y : Y, (∀ i, y i ∈ K i) → φ (1, y) = 1) ∧
        (∀ i ∉ W, ∀ a : G i, φ (1, RestrictedProduct.mulSingle K i a) = 1)
      (∀ φ, admissible φ → ∃! χ : Q →ₜ* ℂˣ, ∀ x, χ (q x) = φ (x, 1)) ∧
      (∀ χ : Q →ₜ* ℂˣ, ∃! φ, admissible φ ∧ ∀ x, χ (q x) = φ (x, 1))

end Langlands.Stabilization.Ordinary.Local
