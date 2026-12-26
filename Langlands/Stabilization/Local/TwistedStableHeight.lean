import Langlands.Stabilization.Local.TwistedExterior
import Langlands.Endoscopy.SimultaneousTransfer.StableConvergence
import Langlands.Endoscopy.SimultaneousTransfer.OrbitFactors
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality

/-! # Downstairs heights of stable auxiliary evaluations -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (Y : StableSpace F)

def stableHeight (p : Regular Y.φ) : HeightImage Y.θ :=
  (twistedHeight Y.θ).height (Y.E.project p.val)

def stableSlice (p : Regular Y.φ) : Set (rationalPoints Y.H) :=
  {y | (twistedHeight Y.θ).height y = stableHeight Y p}

def TwistedStableHeightStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (Y : StableSpace F),
    (∀ p q, geometricConjugate Y.θ p q →
      (twistedHeight Y.θ).height p = (twistedHeight Y.θ).height q) ∧
    (∀ p : Regular Y.φ, Y.tests.eval p ∈ stableGeom Y ∧
      Y.tests.eval p ∈ onSet (A := Y.tests) (Y.E.testSpace Y.S.χ).subtype
        Y.E.project (stableSlice Y p)) ∧
    ∀ Ω : Set (rationalPoints Y.H), IsCompact Ω → ∃ E : Finset (HeightImage Y.θ),
      ∀ p : Regular Y.φ, stableHeight Y p ∉ E →
        Disjoint (stableSlice Y p) (saturation (Conjugators (rationalTwist Y.θ)) Ω)

end Langlands.Stabilization.Local.Twisted
