import Langlands.Stabilization.Local.TwistedStableHeight
import Langlands.Stabilization.Local.TwistedSubtraction

/-! # Stable orbital classes on the projected height chart -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}
  {N : Type} {B : CentralTower Y N}

/-- Compact support of a slice is measured at the downstairs height. -/
def lowerHeight (Y : StableSpace F) :
    HeightChart (rationalPoints Y.J) (HeightImage Y.θ) where
  linear := (twistedHeight Y.θ).linear.comp Y.E.project.toAdditive
  origin := (twistedHeight Y.θ).origin
  loc U := ((twistedHeight Y.θ).loc U).preimage Y.E.continuous_project

/-- The character projection of compact tests of the upper Levi. -/
structure BottomAverage (B : CentralTower Y N) where
  proj : SchwartzBruhat (rationalPoints Y.J) →ₗ[ℂ] Y.E.testSpace Y.S.χ
  onto : Function.Surjective proj
  formula : ∀ f x, (proj f).val x = ∫ z, f (B.center z * x) * (B.χ z : ℂ) ∂B.dz

abbrev LowerChart (Y : StableSpace F) := OrbitalChart (lowerHeight Y) (Regular Y.φ)

def BottomAverage.Realizes (P : BottomAverage B) (O : LowerChart Y) : Prop :=
  O.haar = Y.tests.haar ∧ O.ht = stableHeight Y ∧
    ∀ p f, O.value p f = Y.tests.orbital p (P.proj f)

def TwistedStableChartStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}
    {N : Type} {B : CentralTower Y N} (P : BottomAverage B),
    (∃ O : LowerChart Y, P.Realizes O ∧
      ∃ e : O.compact.Q ≃ₗ[ℂ] Y.tests.Q,
        ∀ f, e (O.compact.classOf f) = Y.tests.classOf (P.proj f)) ∧
    ∀ (O : LowerChart Y), P.Realizes O → ∀ (T : MeasuredTree.{w} Y) (R : T.Construction)
      (i : T.Node) (f : (T.ordinary i).Q) (x : O.almost.Q),
      (∀ (p : Regular Y.φ) (h : Y.tests.eval p ∈ stableGeom Y),
        O.almost.eval p x = R.raw ⟨Y.tests.eval p, h⟩ i f) →
      ∃ E : Finset (HeightImage Y.θ), x = O.ofCompact (∑ a ∈ E, O.component a x)

end Langlands.Stabilization.Local.Twisted
