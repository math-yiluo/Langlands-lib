import Langlands.Stabilization.Local.Archimedean.StableOrbitalComparison
import Langlands.Stabilization.Local.EndoscopicTheta

/-! # The real compact weighted integral at one Levi datum (MW IX.6.10) -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Local.Archimedean

open CompactSystem

universe w r k l

variable {M : RealLevi} {D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)}
  {Idx : Type w} (N : Idx → RealIntegralNode M D)
  {B : Idx → Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  (S : StableSystem.{0,0,w,r,k} (fun G => (N G).tests) B W)

/-- The real endoscopic compact weighted sum before decomposition of the
orbital distribution on a K-space. The distribution argument in IX.6.10
ranges over the stable regular part of `D`. -/
def realFirstIntegral {C : Tests.{0,0}} (F : EndoscopicFamily.{0,0,w,k,l} C B W)
    (δ : D) : C.Q →ₗ[ℂ] ℂ := F.theta S (realIntegralRow N δ)

/-- Quasisplit inner convention for the identity Levi datum. -/
def realPrincipalIntegral (G : Idx) (δ : D) : (N G).tests.Q →ₗ[ℂ] ℂ :=
  EndoscopicFamily.principal S (realIntegralRow N δ) G

/-- Formula on arbitrary lifts under descent, linearity, support, membership
in the span of the ordinary weighted rows and cancellation at the identity. -/
def RealFirstIntegralStatement : Prop :=
  RealCompactIntegralStatement.{0} → RealStableIntegralStatement.{w,r,k} →
  StableOrbitalComparisonStatement.{w,r,k,0} →
  EndoscopicFamily.EndoscopicThetaStatement.{0,0,w,r,0,k,l,0} →
  ∀ {M : RealLevi} {D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)}
    {Idx : Type w} (N : Idx → RealIntegralNode M D)
    {B : Idx → Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{0,0,w,r,k} (fun G => (N G).tests) B W),
    (∀ G, (N G).Bounded) →
    (∀ G δ, (N G).tests.kernel ≤ LinearMap.ker ((N G).onTest δ)) →
    (∀ {C : Tests.{0,0}} (F : EndoscopicFamily.{0,0,w,k,l} C B W),
      IsLinearMap ℂ (realFirstIntegral N S F) ∧
      (∀ f, HasRealOrbitalBound M.α (fun δ => realFirstIntegral N S F δ f) ∧
        (fun δ => realFirstIntegral N S F δ f) ∈ realWeightedSpan N) ∧
      ∀ δ, (∀ s, S.Descends (realIntegralRow N δ) (F.groupAt s)) →
        ∀ f (g : ∀ s, (N (F.groupAt s)).tests.Q), (∀ s, S.proj (F.groupAt s) (g s) = F.transfer s f) →
          realFirstIntegral N S F δ f =
            ∑ s, F.coeff s • realStableIntegral N S δ (F.groupAt s) (g s)) ∧
    ∀ G δ, realPrincipalIntegral N S G δ = realIntegralRow N δ G ∧
      ∀ f, realPrincipalIntegral N S G δ ((N G).tests.classOf f) = (N G).onTest δ f

end Langlands.Stabilization.Local.Archimedean
