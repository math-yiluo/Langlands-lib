import Langlands.Geometry.Building.DepthZero.GeneralLinear.CentralizerZero
import Langlands.Geometry.Building.TameDescent.WeilRestriction
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedProof
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity

/-! # Positive depth on split tori and their Weil restrictions -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F

/-- At positive depth a split torus needs only the geometric character tests. -/
theorem minimalCongruentPoints_eq_geometric_of_split
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp) (hSplit : IsSplitTorus T.toGrp) {s : ℝ≥0} (hs : 0 < s) :
    minimalCongruentPoints F T hT s = localGeometricCharacterCongruence F T s := by
  have h := GeneralLinearParahoric.isInducedTorus_of_isSplitTorus T hSplit
  exact (minimalCongruentPoints_eq_localTorusFiltration_of_induced F T h s).trans
    (localTorusFiltration_eq_geometric_of_induced F T h hs)

/-- A Weil restriction of a split torus is induced over the lower field, so its
positive minimal congruent terms are also detected by geometric characters. -/
theorem minimalCongruentPoints_eq_geometric_of_weil_split
    (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (T : CommGroupScheme (Spec (CommRingCat.of L))) [IsAffine T.X.left]
    [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] (hSplit : IsSplitTorus T.toGrp)
    (U : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine U.X.left]
    (hU : IsTorus U.toGrp) (j : U.toGrp ≅ weilRestriction K L T.toGrp)
    {r : ℝ≥0} (hr : 0 < r) :
    minimalCongruentPoints F U hU r = localGeometricCharacterCongruence F U r := by
  have hT := GeneralLinearParahoric.isInducedTorus_of_isSplitTorus T hSplit
  have h : IsInducedTorus U := IsInducedTorus.of_iso j
    (AffineWeil.isInducedTorus_commGroupScheme K L T hT)
  exact (minimalCongruentPoints_eq_localTorusFiltration_of_induced F U h r).trans
    (localTorusFiltration_eq_geometric_of_induced F U h hr)

end Langlands.Geometry.Building
