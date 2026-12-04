import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergStatements
import Langlands.Covering.BrylinskiDeligne.FullSteinbergConjugation
import Langlands.Covering.BrylinskiDeligne.SteinbergRootGroupBruhat
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.GroupScheme.Rational.QuasiSplitSimplyConnectedRootGenerationProof
import Langlands.GroupScheme.SimplyConnected.SplitNecessity
import Langlands.GroupScheme.Torus.MaximalSplitComparison

/-! # Steinberg's presentation for the full pinned Steinberg group -/

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence SteinbergRootGroup
open HigherRankSteinberg (pointMatrix)

set_option backward.isDefEq.respectTransparency false in
/-- Steinberg's presentation of the rational points of a pinned split simply connected group,
for every root system: the full torus-defect quotient maps bijectively onto the rational
points. -/
theorem pinnedFullSteinbergPresentation : PinnedFullSteinbergPresentationStatement.{u} := by
  classical
  intro k _ G _ p hsc D M
  let _ : Module.Finite ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
  let _ : Module.Free ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
  let _ : p.rootDatum.IsReduced := p.isReduced
  let _ : IsAffineHom M.H.X.hom := M.affine
  let _ : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
  let _ : Smooth M.H.X.hom := M.smooth
  have hspan : p.rootDatum.corootSpan ℤ = ⊤ :=
    splitSimplyConnectedCorootSpan k G hsc p.torus p.isSplitTorus p.inclusion p.isMaximalTorus
      p.rootIndex p.rootDatum p.isRootDatum p.isReduced
  let R := fullTorusRootGroup D M
  have hproj : pinnedFullTorusDefectProjection p M =
      (rationalPoints.map (p.chevalleyIso M).groupIso.hom).comp R.projection :=
    FullTorusDefectQuotient.hom_ext _ fun α t => by
      rw [pinnedFullTorusDefectProjection_rootGenerator, MonoidHom.comp_apply]
      exact congrArg (rationalPoints.map (p.chevalleyIso M).groupIso.hom)
        (R.projection_root α t).symm
  constructor
  · intro g z he
    let e := rationalPoints.mapEquiv (p.chevalleyIso M).groupIso
    rw [hproj] at he
    change e (R.projection g) = e (R.projection z) at he
    have hm : matrixProjection R g = matrixProjection R z :=
      congrArg (pointMatrix D M) (e.injective he)
    apply mul_inv_eq_one.mp
    apply matrixProjection_eq_one (fullTorusRootGroup_satisfiesTorusRelations D M)
      (simpleWeylConj_fullTorusRootGroup D M) hspan
    rw [map_mul, map_inv, hm, mul_inv_cancel]
  · let q := pinnedFullTorusDefectProjection p M
    have hgen : relativeRootGeneratedSubgroup p.inclusion = ⊤ :=
      quasiSplitSimplyConnectedRootGenerationStatement_proof k G hsc p.isQuasiSplit p.torus
        p.inclusion (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus)
    have hle : relativeRootGeneratedSubgroup p.inclusion ≤ q.range := by
      apply (relativeRootGeneratedSubgroup_le_iff p.inclusion q.range).mpr
      intro α hα y hy
      rw [relativeRoots_eq_roots, ← p.isRootDatum.2.1] at hα
      obtain ⟨j, rfl⟩ := hα
      obtain ⟨s, hs⟩ := (p.chevalleyRootCoordEquiv M j).surjective ⟨y, hy⟩
      let c := ChevalleyData.signUnit (k := k) (D.toChevalleyData.steinbergSign j)
      refine ⟨FullTorusDefectQuotient.rootGenerator _ j (((c⁻¹ : kˣ) : k) * s.toAdd), ?_⟩
      have hc : ((D.toChevalleyData.steinbergSign j : ℤ) : k) = (c : k) :=
        (ChevalleyData.coe_signUnit _).symm
      change pinnedFullTorusDefectProjection p M (FullTorusDefectQuotient.rootGenerator _ j
        (((c⁻¹ : kˣ) : k) * s.toAdd)) = y
      rw [pinnedFullTorusDefectProjection_rootGenerator, pinnedSteinbergRoot_eq_rationalPoint, hc,
        ← mul_assoc, show (c : k) * ((c⁻¹ : kˣ) : k) = 1 from c.mul_inv, one_mul,
        p.chevalleyRootParametrization_rationalPoint]
      exact congrArg Subtype.val hs
    rw [hgen] at hle
    exact fun y => hle (Subgroup.mem_top y)

end Langlands.Covering.BrylinskiDeligne
