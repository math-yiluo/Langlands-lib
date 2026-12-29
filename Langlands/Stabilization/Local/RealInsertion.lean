import Langlands.Stabilization.Local.Archimedean.RealGeometricComparison
import Langlands.Stabilization.Local.WeightedReal.RealInvariantQuotient

/-! # The real insertion in the regular splitting formula of MW X.7.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3500
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open Langlands.AlgebraicGeometry.PointTopology Langlands.QuotientIntegration
open SimultaneousTransfer Transfer.Archimedean Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances Classical

namespace Langlands.Stabilization.Local.RealInsertion
open WeightedReal Langlands.Stabilization.Local.Archimedean Weighted

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- The two compact expansions for a proper K-space Levi. -/
structure System where
  A : Tests.{0,0}
  C : Tests.{0,0}
  K : Type
  [fk : Fintype K]
  O : K → RealComponent A C
  L : Type
  [order : PartialOrder L]
  [bot : OrderBot L]
  [top : OrderTop L]
  [fl : Fintype L]
  V : L → Type
  [add : ∀ l, AddCommGroup (V l)]
  [mod : ∀ l, Module ℂ (V l)]
  S : RealLeviSlots O V
  c : ∀ l, C.Q →ₗ[ℂ] V l
  c' : ∀ l, C.Q →ₗ[ℂ] V l
  W : Type
  [grp : Group W]
  [topol : TopologicalSpace W]
  J : Type
  [fj : Fintype J]
  E : J → WeightedTransfer A W
  U : ∀ i, Submodule ℂ (Dist (E i).target)
  P : ∀ i, RealIntegralDatum.{0,0,0,0} (E i).target C W
  R : ∀ i H, RealInvariantRows ((P i).N H)
  B : ∀ (_ : ∀ i, U i) (_ : C.Q) i, LinkExpansion.{0,0,0,0,0} (P i).F.coeff V

attribute [instance] System.fk System.order System.bot System.top System.fl System.add System.mod
  System.grp System.topol System.fj

namespace System
variable (D : System)

abbrev Decomposition := ∀ i, D.U i
abbrev T := leviTransferSum D.E D.U

def endoscopic (d : D.Decomposition) (f : D.C.Q) : ℂ :=
  ∑ i, (D.P i).invariant (D.R i) (d i) f

def compactDifference (d : D.Decomposition) (f : D.C.Q) : ℂ :=
  (∑ i, (D.P i).row (d i) f) - realComponentSum D.O (D.T d) f

def thetaDifference (f : D.C.Q) : D.V ⊥ := D.c' ⊥ f - D.c ⊥ f

/-- The links, with induction only below the top for invariant rows and
only above the bottom for the compact theta maps. -/
structure Links : Prop where
  proper : (⊥ : D.L) ≠ ⊤
  coordinates : D.S.Coordinates D.c
  fibres : ∀ d f i, (D.P i).Fibres (D.R i) (d i) f (fun l => D.c' l f) (D.B d f i)
  above : ∀ l, l ≠ ⊥ → D.c' l = D.c l
  below : ∀ d f l, l ≠ ⊤ → ∀ v, ∑ i, (D.B d f i).lower l v = D.S.row (D.T d) l v

end System

/-- Ordinary orbital integration on the almost compact quotient. -/
def Computes (X : RealLevi) (ev : Regular X.α → X.Iac →ₗ[ℂ] ℂ) : Prop :=
  ∀ p (g : X.ac), ev p (X.project g) =
    Transfer.twistedOrbitalIntegral (rationalPoints.mapEquiv X.α) p.val (X.D.orbit p) X.D.ω g.val

def Density (X : RealLevi) : Prop :=
  letI := rationalPoint_t2Space ℝ X.G
  ∀ p : Regular X.α, OrbitalDensityStatement.{0,0,0,0,0} X.V (rationalPoints X.G) _ (X.D.orbit p).ν
    (cosetOrbit (rationalTwist X.α) p.val le_rfl)
    (weightedOrbit (rationalTwist X.α) p.val le_rfl X.D.ω (fun _ => 1))

/-- Component coordinates. The compact representative is required to give
only the compact discrepancy, before subtraction of the theta difference. -/
structure Component (D : System) (X : RealLevi) where
  regular : Set (Regular X.α)
  point : Regular X.α → Dist D.A
  read : D.V ⊥ →ₗ[ℂ] X.Iac
  epsilon : D.C.Q →ₗ[ℂ] X.Iac
  bottom : ∀ p ∈ regular, ∀ t (g : X.ac), X.project g = read t →
    D.S.row (point p) ⊥ t =
      Transfer.twistedOrbitalIntegral (rationalPoints.mapEquiv X.α) p.val (X.D.orbit p) X.D.ω g.val
  glue : ∀ f, ∃ g : X.smoothTest,
    epsilon f = X.project (includeCompactTest X.V X.Z X.smooth g) - read (D.thetaDifference f) ∧
      ∀ p ∈ regular, ∀ d, D.T d = point p →
        D.compactDifference d f = realSourceForm X.V X.D p X.orbital g

/-- The top term retained in IX.8.3 and its evaluation at a real place.
The invariant comparison at the top is a consequence if the insertion vanishes. -/
def Statement : Prop :=
  RealGeometricComparisonStatement.{0,0,0,0,0,0,0,0,0,0} → RealIntegralLinkStatement →
  LinkExpansion.RegroupStatement.{0,0,0,0,0} → RealInvariantQuotientStatement →
  ∀ D : System, D.Links →
    (∀ d f, D.compactDifference d f = D.S.row (D.T d) ⊥ (D.thetaDifference f) +
      (D.endoscopic d f - D.S.ordinary (D.T d) f)) ∧
    ∀ X : RealLevi, Density X → ∃! ev, Computes X ev ∧
      ∀ (Y : Component D X) p, p ∈ Y.regular → ∀ d, D.T d = Y.point p →
        (∀ f, D.S.ordinary (Y.point p) f - D.endoscopic d f = -ev p (Y.epsilon f)) ∧
        (∀ d', D.T d' = Y.point p → D.endoscopic d' = D.endoscopic d)

#check System.Links
#check Component
#check Statement

end Langlands.Stabilization.Local.RealInsertion
