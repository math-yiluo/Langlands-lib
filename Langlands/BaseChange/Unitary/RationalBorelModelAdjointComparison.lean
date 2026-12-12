import Langlands.BaseChange.Unitary.RationalBorelModelAdjointPoints
import Langlands.BaseChange.Unitary.RationalBorelModelTorusLevel
import Langlands.Geometry.Building.Kottwitz.ReductiveMap

/-! # The adjoint comparison of rational Borel models -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel.IntegralAdjointPair

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
  {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {M : RationalBorelModel k B} (D : M.IntegralAdjointPair) (C : D.OppositeDirection)

/-- The torus quotient extends over the two torus models. -/
def torusModelQuotient :
    letI := D.pointTopology
    M.torusModel.Hom (D.rationalModel C).torusModel D.genericTorusQuotient := by
  letI := D.pointTopology
  refine ⟨D.extension.torus.projection, ?_⟩
  change (GroupScheme.baseChange (fractionBaseMap k)).map D.extension.torus.projection ≫ 𝟙 _ =
    M.torusModel.genericIso.hom ≫ M.torusModel.genericIso.inv ≫
      (GroupScheme.baseChange (fractionBaseMap k)).map D.extension.torus.projection
  simp

variable {Z : FieldCommGroup k} {z : Z.toGrp ⟶ M.group}

/-- The induced centre gives surjectivity of the adjoint torus map on field points. -/
theorem genericTorusQuotient_surjective (hZ : IsInducedTorus Z) (hz : IsSchemeTheoreticCenter z) :
    Function.Surjective (rationalPoints.map D.genericTorusQuotient) :=
  rationalPoints_map_surjective_of_affine _
    (inducedTorusQuotientPointSurjectivity k k Z M.torus.toGrp D.genericTorus.toGrp
      (D.centerToTorus hz) D.genericTorusQuotient hZ (D.centerToTorus_closed hz)
      (isCentral_to_commGroupScheme _)
      M.isBorelPair.2.1.isConnectedReductive_of_fieldSplitting
      D.genericBorelPair.2.1.isConnectedReductive_of_fieldSplitting
      (D.genericTorusQuotient_fppf hz))

/-- The adjoint quotient and its comparison with the specified rational Borel model. -/
theorem nonempty_comparison (hZ : IsInducedTorus Z) (hz : IsSchemeTheoreticCenter z) :
    let := D.pointTopology
    Nonempty (AdjointComparison M (D.rationalModel C)) := by
  let := D.pointTopology
  let a := chosenChoice k M.group M.reductive
  have hd := a.isCover.isDerivedSubgroup
  obtain ⟨Q, q, _, hq, hQt, _⟩ :=
    cocenterQuotientExistence k M.group a.derived a.derivedInclusion M.reductive hd
  exact ⟨{
      center := Z
      center_induced := hZ
      centerToTorus := D.centerToTorus hz
      centerInGroup := by simpa only [D.centerToTorus_comp hz] using hz
      centerInTorus := D.centerToTorus_closed hz
      quotient := D.genericQuotient
      isAdjointQuotient := D.isGenericQuotient
      quotientTorus := D.genericTorusQuotient
      quotientTorus_fppf := D.genericTorusQuotient_fppf hz
      torus_square := D.genericTorusSquare
      quotientBorel := D.genericBorelQuotient
      borel_square := D.genericBorelSquare
      radicalIso := D.genericRadicalIso
      radical_square := D.genericRadicalSquare
      pT := torusPointMap (M := M) (N := D.rationalModel C) D.genericTorusQuotient
      pT_on_points := torusPointMap_on_points (M := M) (N := D.rationalModel C)
        D.genericTorusQuotient
      pT_torusLevel := torusPointMap_torusLevel (M := M) (N := D.rationalModel C)
        (D.torusModelQuotient C)
        (D.genericTorusQuotient_surjective hZ hz)
      derived := a.derived
      derivedMap := a.derivedInclusion
      isDerived := hd
      cocenter := Q
      cocenterTorus := hQt
      cocenterQuotient := q
      cocenter_fppf := hq }⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel.IntegralAdjointPair
