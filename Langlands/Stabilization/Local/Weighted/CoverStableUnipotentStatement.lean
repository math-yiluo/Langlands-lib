import Langlands.Stabilization.Local.Weighted.CoverStableProjectionStatement
import Langlands.Stabilization.Local.Weighted.CoverUnipotentStatement

/-! # The stable unipotent isomorphism for a covering -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open scoped TensorProduct Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (A : StableSource X)

/-- Stable distributions carried by rational unipotent orbits. -/
abbrev stableUnip : Submodule ℂ (unip X) := stableIn A {x | unipotentPoint x}

abbrev measuredStableUnip := (stableUnip A) ⊗[ℂ] HaarLine.DualMes (rationalPoints X.G)

/-- Forget stability in the coordinates of the dual Haar line. -/
def forgetStable : measuredStableUnip A →ₗ[ℂ] measuredUnip X :=
  (HaarLine.distCoord X.D.dg (unip X)).symm.toLinearMap.comp
    ((stableUnip A).subtype.comp (HaarLine.distCoord X.D.dg (stableUnip A)).toLinearMap)

end CentralCoverChart
open CentralCoverChart

/-- The stable unipotent isomorphism in MW III.3.5 and its compatibility
with the maps on all unipotent distributions, including measure factors. -/
def CoverStableUnipotentLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S : SourceSpace F} (C : CentralCoverChart G S),
    C.RegularPassage → C.StableChart → (∃ U, C.Representatives U) →
    (∀ r : Regular G.α, r.val ∈ C.downstairs → torus G r = (rationalTwist G.α).centralizer r.val) →
    HasStableCuts G C.downstairs → HasStableCuts S C.upstairs →
    {x | unipotentPoint x} ⊆ C.upstairs → {y | unipotentPoint y} ⊆ contracting G →
    ∀ (R : StableSource G) (A : StableSource S),
    ∃ (P : unip S →ₗ[ℂ] unip G) (L : unip G →ₗ[ℂ] unip S)
      (e : stableUnip A ≃ₗ[ℂ] stableUnip R) (m : measuredStableUnip A ≃ₗ[ℂ] measuredStableUnip R),
      (∀ T : C.Passage,
        (∀ a : unip S, ∃ b : geomIn S C.upstairs, b.val = a.val ∧ (T.forward b).val = (P a).val) ∧
        (∀ b : unip G, ∃ a : geomIn G C.downstairs, a.val = b.val ∧ (T.reverse a).val = (L b).val)) ∧
      (∀ a, (e a).val = P a.val) ∧ (∀ b, (e.symm b).val = L b.val) ∧
      (∀ a, HaarLine.distCoord G.D.dg (stableUnip R) (m a) =
        e (HaarLine.distCoord S.D.dg (stableUnip A) a)) ∧
      (∀ a, forgetStable R (m a) = withMeasures P (forgetStable A a)) ∧
      (∀ b, forgetStable A (m.symm b) = withMeasures L (forgetStable R b))

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.stableUnip
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.measuredStableUnip
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.forgetStable
#check Langlands.Stabilization.Local.Weighted.CoverStableUnipotentLaws
end Langlands.Stabilization.Local.Weighted
