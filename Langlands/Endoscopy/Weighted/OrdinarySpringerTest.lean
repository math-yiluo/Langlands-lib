import Langlands.Endoscopy.Weighted.OrdinaryPlace
import Langlands.Endoscopy.Weighted.SpringerLieComparison

/-! # The geometric test of an ordinary chart on one branch -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Ngo.Hitchin.DiscLoop
open Langlands.LocalGalois.Separable.UnramifiedCompletion
open scoped CategoryTheory.MonObj ValuativeRel
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.Weighted.OrdinaryPlace
open scoped RationalLie
attribute [local instance] LocalLieFamily.upperAffine
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (P : OrdinaryPlace F)

/-- The ordinary test before combining the branches into a Frobenius cycle. -/
def branchTest : P.orbits.orbits.GeometricTest := P.chart.completedTest P.Fr P.geometric

/-- The reference vector in the Lie algebra over the completed field. -/
def completedVector : RationalLie.Space (baseChanged F (CompletedField F) P.C.G) :=
  RationalLie.extend (CompletedField F) (P.U.ambientBaseVector P.b)

private theorem representative {L : Type u} [Field L] [ValuativeRel L]
    {G : GroupScheme (Spec (.of L))} [IsAffineHom G.X.hom]
    (M : IntegralModel ↥𝒪[L] L G) (x : RationalLie.Space G) (g : rationalPoints G) :
    (QuotientGroup.mk g : rationalPoints G ⧸ M.integralPoints).out⁻¹ • x ∈
      RationalLie.lattice M ↔ g⁻¹ • x ∈ RationalLie.lattice M := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (s := M.integralPoints) g
  rw [hk, mul_inv_rev, mul_smul, RationalLie.smul_mem_lattice M (M.integralPoints.inv_mem k.property)]

theorem branchTest_mk (g : P.ambient) :
    P.branchTest.keep (QuotientGroup.mk g) ↔
      (RationalLie.rationalAdjoint (baseChanged F (CompletedField F) P.C.G)).smul
        g⁻¹ P.completedVector ∈ RationalLie.lattice (P.C.B.baseChangeValued (CompletedField F)) :=
  representative (P.C.B.baseChangeValued (CompletedField F)) P.completedVector g

variable {k : Type u} [Field k]
  {U : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of k))))}
  (D : Loop.SpringerDatum (k := CommRingCat.of k) U)
  (p : P.ambient ≃* (Loop.loop U).obj (selfTest (CommRingCat.of k)))

/-- Disc and Lie scheme comparisons at a single geometric branch. -/
abbrev BranchComparison := CompletedLoops.SpringerLieComparison D
  (P.C.B.baseChangeValued (CompletedField F)) p P.completedVector

theorem branchTest_iff (C : P.BranchComparison D p) (g : P.ambient) :
    P.branchTest.keep (QuotientGroup.mk g) ↔ D.IntegralOrbit (p g) :=
  (P.branchTest_mk g).trans (C.integral_iff g).symm

end Langlands.Endoscopy.Weighted.OrdinaryPlace
