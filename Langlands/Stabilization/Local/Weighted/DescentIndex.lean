import Langlands.Stabilization.Local.Weighted.EndoscopicIndex
import Langlands.Stabilization.Local.Weighted.DescentCoefficients

/-! # Fixed centers in the comparison of descent coefficients -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted

/-- The common torus coordinates for an elliptic pair in MW II.1.14(4).
The original centers use intersection with the connected fixed torus as
in II.1.12(1). The three joins encode surjectivity on the quotients. -/
structure DescentCenters (T : Type*) [CommGroup T] where
  G : Subgroup T
  M : Subgroup T
  L : Subgroup T
  R : Subgroup T
  G' : Subgroup T
  M' : Subgroup T
  L' : Subgroup T
  R' : Subgroup T
  hGM : G ≤ M
  hGL : G ≤ L
  hGG' : G ≤ G'
  hLL' : L ≤ L'
  hG'L' : G' ≤ L'
  coverM : M ⊔ G' = M'
  coverR : M ⊔ L = R
  coverR' : R ⊔ L' = R'

namespace DescentCenters

variable {T : Type*} [CommGroup T] (C : DescentCenters T)

/-- The projection `p₂` in reduced torus coordinates. -/
abbrev projection := centerQuotientMap C.M C.R C.G C.L

/-- `X` of II.1.14(4), for an elliptic ambient parameter. -/
def weight : ℂ :=
  endoscopicFactor True (centerIndex C.M C.M') (centerIndex C.G C.G') /
    (C.G'.relIndex (C.M' ⊓ C.L') : ℂ)

end DescentCenters
end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.DescentCenters.projection
