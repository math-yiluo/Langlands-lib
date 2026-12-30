import Langlands.Endoscopy.Archimedean.PaleyWienerEigenrow

/-! # Invariance under split translations in elliptic coordinates -/

noncomputable section
open scoped NNReal
namespace Langlands.Endoscopy.Archimedean.PW

/-- Translation along the real split direction indexed by `j`, in transform coordinates. -/
def IsSplitTranslate {I : Type*} {n : ℕ} {d : I → ℝ≥0} (j : Fin n) (t : ℝ)
    (f g : (uniformData n d).Space) : Prop :=
  ∀ i (z : Parameter n), (uniformData n d).read g i z =
    Complex.exp (t * z j) * (uniformData n d).read f i z

/-- Split translates exist, and a continuous functional descends to the split
quotient precisely when it is invariant under them. -/
def PaleyWienerSplitStatement : Prop :=
  ∀ {I : Type*} (n : ℕ) (d : I → ℝ≥0),
    (∀ j t (f : (uniformData n d).Space), ∃! g, IsSplitTranslate j t f g) ∧
    ∀ L : (uniformData n d).Space →L[ℂ] ℂ,
      KillsCoordinates L ↔ ∀ j t f g, IsSplitTranslate j t f g → L g = L f

end Langlands.Endoscopy.Archimedean.PW
