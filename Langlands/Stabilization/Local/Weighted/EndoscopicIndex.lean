import Langlands.Stabilization.Coefficient.Geometry

/-! # Local endoscopic coefficients and the comparison of centers -/

noncomputable section
open Classical
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.Local.Weighted

/-- MW II.1.12, with the two indices ordered from Levi to ambient group. -/
def endoscopicFactor (elliptic : Prop) (levi ambient : ℕ) : ℂ :=
  if elliptic then (levi : ℂ) / (ambient : ℂ) else 0

/-- `Z` is the full original dual center and `Z'` the Galois-fixed endoscopic
dual center. The relative index takes the intersection inside `Z'`. -/
def centerIndex {H : Type*} [Group H] (Z Z' : Subgroup H) : ℕ :=
  Z.relIndex Z'

/-- Matrix coordinates of the index in II.1.12. -/
def matrixCenterIndex {W : Type*} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a) : ℕ :=
  centerIndex (center L.toMatrixLGroup) (Coefficient.fixedH D)

/-- Local endoscopic weight in the two matrix realizations. -/
def matrixEndoscopicFactor {W : Type*} [Group W] [TopologicalSpace W]
    {M G : TwistedMatrixLGroup W} {a : W → ComplexGL M.n} {b : W → ComplexGL G.n}
    (D : EndoscopicDatum M a) (E : EndoscopicDatum G b) : ℂ :=
  endoscopicFactor E.IsElliptic (matrixCenterIndex D) (matrixCenterIndex E)

/-- The map of II.1.12(1) in common torus coordinates after identifying
the original quotient with the quotient of the two intersections. -/
def centerQuotientMap {T : Type*} [CommGroup T] (M M' G G' : Subgroup T) :
    (↥(M ⊓ M' : Subgroup T) ⧸ (G ⊓ G' : Subgroup T).subgroupOf (M ⊓ M')) →*
      (M' ⧸ G'.subgroupOf M') :=
  QuotientGroup.map _ _ (Subgroup.inclusion (show M ⊓ M' ≤ M' from inf_le_right))
    (fun _ hx => hx.2)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.matrixEndoscopicFactor
#check Langlands.Stabilization.Local.Weighted.centerQuotientMap
