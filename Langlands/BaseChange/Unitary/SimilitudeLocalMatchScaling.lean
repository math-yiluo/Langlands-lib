import Langlands.BaseChange.Unitary.SimilitudeGlobalTests

/-! Simultaneous renormalization of the measures in a local stable comparison. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.BaseChange.Unitary

/-- A common positive multiple of all ordinary and twisted centralizer measures
preserves local matching and scales every orbital integral reciprocally. -/
def SimilitudeLocalMatchScaling : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffine H.X.left]
    (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (j : G ⟶ H) (τ : Aut H) (l : ℕ)
    (v : Langlands.Global.FinitePlace k)
    {mu : Measure (PlaceGroupPoints k G (.inr v))} {mu' : Measure (PlaceGroupPoints k H (.inr v))}
    (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) mu)
    (m' : SimilitudeLocalOrbitalMeasures
      (H.affinePointsTarget τ.asIso.hom (placeCompletion k (.inr v))) mu')
    (s : Bool) (f : PlaceGroupPoints k G (.inr v) → ℂ) (φ : PlaceGroupPoints k H (.inr v) → ℂ)
    (r : Bool), SimilitudeLocalTestsMatch i j τ l v m m' s f φ r →
    ∀ c : ℝ≥0, 0 < c →
    ∃ (n : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) mu)
      (n' : SimilitudeLocalOrbitalMeasures
        (H.affinePointsTarget τ.asIso.hom (placeCompletion k (.inr v))) mu'),
      SimilitudeLocalTestsMatch i j τ l v n n' s f φ r ∧
      (∀ x, n.centralizer x = c • m.centralizer x ∧ n.quotient x = c⁻¹ • m.quotient x ∧
        n.value f x = c⁻¹ • m.value f x) ∧
      (∀ u, n'.centralizer u = c • m'.centralizer u ∧ n'.quotient u = c⁻¹ • m'.quotient u ∧
        n'.value φ u = c⁻¹ • m'.value φ u)

end Langlands.BaseChange.Unitary
