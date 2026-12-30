import Langlands.Endoscopy.Archimedean.PaleyWienerCoordinateIdeal
import Langlands.Endoscopy.Archimedean.PaleyWienerProjection

/-! # Eigenfunctionals on elliptic Paley–Wiener coordinates -/

noncomputable section
open scoped NNReal

namespace Langlands.Endoscopy.Archimedean.PW

/-- A functional kills the derivatives in the split directions. -/
def KillsCoordinates {I : Type*} {n : ℕ} {d : I → ℝ≥0}
    (L : (uniformData n d).Space →L[ℂ] ℂ) : Prop :=
  ∀ (j : Fin n) (f g : (uniformData n d).Space),
    (∀ i (z : Parameter n), (uniformData n d).read g i z =
      z j * (uniformData n d).read f i z) → L g = 0

/-- Values at zero suffice for a functional killing the split derivatives.
A joint eigenrelation with finite character fibre then gives a unique finite row.
The element realizing a central derivative may depend on the input family. -/
def PaleyWienerEigenrowStatement : Prop :=
  ∀ {I : Type*} (n : ℕ) (d : I → ℝ≥0) (L : (uniformData n d).Space →L[ℂ] ℂ),
    KillsCoordinates L →
    (∀ f g, (∀ i, (uniformData n d).read f i 0 = (uniformData n d).read g i 0) → L f = L g) ∧
    ((uniformData n d).FiniteSublevels → ∀ {Z : Type*} (χ : I → Z → ℂ) (ψ : Z → ℂ),
      {i | χ i = ψ}.Finite →
      (∀ z f, ∃ g, L g = ψ z * L f ∧ ∀ i,
        (uniformData n d).read g i 0 = χ i z * (uniformData n d).read f i 0) →
      ∃! c : I →₀ ℂ, (∀ i ∈ c.support, χ i = ψ) ∧
        ∀ f, L f = c.sum fun i a => a * (uniformData n d).read f i 0)

end Langlands.Endoscopy.Archimedean.PW
