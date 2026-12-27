import Langlands.Stabilization.Local.Archimedean.RealSupportDetection
import Langlands.Stabilization.Local.StableTheta

/-! # Stable compact real weighted orbital integrals (MW IX.6.5) -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean

namespace Langlands.Stabilization.Local.Archimedean

open WeightedReal CompactSystem

universe w r k

/-- One ambient group of the endoscopic subtraction, with the ordinary compact
recursion above the fixed bottom Levi `M` and the common orbital span `D`. -/
structure RealIntegralNode (M : RealLevi) (D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)) where
  L : Type
  [order : PartialOrder L]
  [finite : Fintype L]
  top : L
  greatest : ∀ l, l ≤ top
  X : L → RealLevi
  C : CompactSystem (fun l => (X l).tests)
  Y : ∀ l, WeightedAmbient M.α M.V (X l).tests
  pair : ∀ l, ∃! P, (Y l).Evaluates P
  span : ∀ l, D = (Y l).span

attribute [instance] RealIntegralNode.order RealIntegralNode.finite

variable {M : RealLevi} {D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)}

namespace RealIntegralNode

variable (N : RealIntegralNode M D)

abbrev tests := (N.X N.top).tests

/-- The test-level compact variant with the given Levi Haar measure. -/
def onTest (δ : D) : N.tests.Test →ₗ[ℂ] ℂ :=
  realCompactIntegral N.C N.Y N.pair M.D.dg D N.span δ N.top

/-- The IX.5.13 (3) bound on the original weighted integrals. -/
def Bounded : Prop :=
  ∀ l f, HasRealOrbitalBound M.α
    (fun δ : D => (N.Y l).J (N.pair l) M.D.dg D (N.span l) δ f)

end RealIntegralNode

variable {Idx : Type w} (N : Idx → RealIntegralNode M D)
  {B : Idx → Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  (S : StableSystem.{0,0,w,r,k} (fun G => (N G).tests) B W)

/-- The compact variant on representatives of ordinary orbital classes. -/
def realIntegralRow (δ : D) : Row (fun G => (N G).tests) ℂ :=
  fun G => ((N G).onTest δ).comp (representative (N G).tests)

/-- IX.6.5 evaluated on a stable orbital distribution in the common span. -/
def realStableIntegral (δ : D) : Row (fun G => (N G).tests) ℂ :=
  S.stableIntegral (realIntegralRow N δ)

/-- The IX.6.5 recursion on arbitrary representatives of transferred classes,
linearity in distributions and propagation of compact orbital support. -/
def RealStableIntegralStatement : Prop :=
  RealCompactIntegralStatement.{0} →
  ∀ {M : RealLevi} {D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)}
    {Idx : Type w} (N : Idx → RealIntegralNode M D)
    {B : Idx → Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{0,0,w,r,k} (fun G => (N G).tests) B W),
    (∀ G, (N G).Bounded) →
    (∀ G δ, (N G).tests.kernel ≤ LinearMap.ker ((N G).onTest δ)) →
    ∀ G, (∀ x, IsLinearMap ℂ (fun δ => realStableIntegral N S δ G x)) ∧
      (∀ x, HasRealOrbitalBound M.α (fun δ => realStableIntegral N S δ G x)) ∧
      ∀ δ, (∀ s, S.Descends (realIntegralRow N δ) (S.child G s)) →
        ∀ f (y : ∀ s, (N (S.child G s)).tests.Q),
          (∀ s, S.proj (S.child G s) (y s) = S.transfer G s ((N G).tests.classOf f)) →
          realStableIntegral N S δ G ((N G).tests.classOf f) =
            (N G).onTest δ f - ∑ s : S.Proper G,
              S.coeff G s • realStableIntegral N S δ (S.child G s) (y s)

end Langlands.Stabilization.Local.Archimedean
