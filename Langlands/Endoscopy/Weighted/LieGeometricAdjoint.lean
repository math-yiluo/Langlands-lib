import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.GroupScheme.Rational.RationalCenterComparisonProof
import Langlands.GroupScheme.Reductive.RootKernelCenter
import Langlands.GroupScheme.Absolute.BorelFieldExtensionMaximality
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.GroupScheme.Lie.GroupAlgebraCoordinates
import Langlands.GroupScheme.GaloisPointRational

/-! # Adjoint action of geometric points modulo their centre -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj

universe u

private theorem geometricCenter_le_schemeCenterPoints {K : Type u} [Field K] [IsAlgClosed K]
    (M : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom M.X.hom]
    (hM : IsConnectedReductive M) : Subgroup.center (rationalPoints M) ≤ schemeCenterPoints M := by
  have : Smooth M.X.hom := hM.smooth
  have : ConnectedSpace M.X.left := hM.connectedSpace
  have := CharacterLatticeProof.isDomain_coord M
  have : Algebra.FiniteType K (Lie.coordinateAlgebra M) := Lie.coordinateAlgebraFiniteType M
  apply RationalCenterComparisonProof.center_le_schemeCenterPoints M
  intro d hd
  exact BorelFieldExtension.exists_algHom_ne_zero (K := K) (R := Lie.coordinateAlgebra M) hd

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K]
  (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
  (hM : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F K)).obj M))

include hM in
/-- Central geometric points act trivially on the whole geometric Lie algebra. -/
theorem center_smul {g : Points K M} (hg : g ∈ Subgroup.center (Points K M))
    (X : Additive (lieKernel M K)) : g • X = X := by
  let MK := (GroupScheme.baseChange (algebraBaseMap F K)).obj M
  have : IsAffineHom MK.X.hom := hM.isAffineHom
  let e : rationalPoints MK ≃* Points K M :=
    (rationalCoeffEquiv K MK).trans (Lie.affineBaseChangeEquiv F K M K)
  rw [← Subgroup.map_center_eq e] at hg
  obtain ⟨z, hz, rfl⟩ := hg
  have hz' := geometricCenter_le_schemeCenterPoints MK hM hz
  have hc := (center MK).comp_mem (ringTestSelfIso K).hom hz'
  obtain ⟨Y, rfl⟩ := (Lie.kernelBaseChangeLinearEquiv F K M K).surjective X
  exact (Lie.kernelBaseChangeLinearEquiv_adjoint F K M (A := K) (rationalCoeffEquiv K MK z) Y).symm.trans
    (congrArg (Lie.kernelBaseChangeLinearEquiv F K M K)
      (Lie.adjoint_eq_self_of_mem_scheme_center MK (rationalCoeffEquiv K MK z) hc Y))

/-- The adjoint representation factored through the centre quotient on geometric points. -/
def adjointQuotient (hM : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F K)).obj M)) :
    Points K M ⧸ Subgroup.center (Points K M) →* Module.End K (Additive (lieKernel M K)) :=
  QuotientGroup.lift _ (GroupScheme.adjoint M K) (by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    exact LinearMap.ext (center_smul K M hM hg))

theorem adjointQuotient_mk (g : Points K M) (X : Additive (lieKernel M K)) :
    adjointQuotient K M hM (QuotientGroup.mk' (Subgroup.center (Points K M)) g) X = g • X := rfl

end Langlands.Endoscopy.Weighted.GeometricLie
