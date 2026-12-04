import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergPresentationStatement
import Langlands.Covering.BrylinskiDeligne.HigherRankSteinbergBruhat
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.GroupScheme.Rational.QuasiSplitSimplyConnectedRootGenerationProof
import Langlands.GroupScheme.SimplyConnected.SplitNecessity
import Langlands.GroupScheme.Torus.MaximalSplitComparison

/-! # Steinberg's presentation for a pinned split simply connected group -/

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence HigherRankSteinberg

set_option backward.isDefEq.respectTransparency false in
/-- Steinberg's presentation of the rational points of a pinned split simply connected group
with indecomposable Cartan matrix and at least two simple roots. -/
theorem pinnedHigherRankSteinbergPresentation : PinnedHigherRankSteinbergPresentationStatement.{u} := by
  classical
  intro k _ G _ p hsc hconn hr D M
  let _ : Module.Finite ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
  let _ : Module.Free ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
  let _ : p.rootDatum.IsReduced := p.isReduced
  let _ : IsAffineHom M.H.X.hom := M.affine
  let _ : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
  let _ : Smooth M.H.X.hom := M.smooth
  let _ : Nontrivial p.base.support := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]
    omega)
  have hspan : p.rootDatum.corootSpan ℤ = ⊤ :=
    splitSimplyConnectedCorootSpan k G hsc p.torus p.isSplitTorus p.inclusion p.isMaximalTorus
      p.rootIndex p.rootDatum p.isRootDatum p.isReduced
  constructor
  · intro g z he
    let e := rationalPoints.mapEquiv (p.chevalleyIso M).groupIso
    change e (chevalleyTorusDefectProjection D M .atLeastTwo g) =
      e (chevalleyTorusDefectProjection D M .atLeastTwo z) at he
    have hm : matrixProjection D M g = matrixProjection D M z :=
      congrArg (pointMatrix D M) (e.injective he)
    apply mul_inv_eq_one.mp
    apply matrixProjection_eq_one D M hconn hspan
    rw [map_mul, map_inv, hm, mul_inv_cancel]
  · let q := pinnedTorusDefectProjection p M .atLeastTwo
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
      refine ⟨TorusDefectQuotient.rootGenerator _ j (((c⁻¹ : kˣ) : k) * s.toAdd), ?_⟩
      have hc : ((D.toChevalleyData.steinbergSign j : ℤ) : k) = (c : k) :=
        (ChevalleyData.coe_signUnit _).symm
      change pinnedTorusDefectProjection p M .atLeastTwo (TorusDefectQuotient.rootGenerator _ j
        (((c⁻¹ : kˣ) : k) * s.toAdd)) = y
      rw [pinnedTorusDefectProjection_rootGenerator, pinnedSteinbergRoot_eq_rationalPoint, hc,
        ← mul_assoc, show (c : k) * ((c⁻¹ : kˣ) : k) = 1 from c.mul_inv, one_mul,
        p.chevalleyRootParametrization_rationalPoint]
      exact congrArg Subtype.val hs
    rw [hgen] at hle
    exact fun y => hle (Subgroup.mem_top y)

end Langlands.Covering.BrylinskiDeligne
