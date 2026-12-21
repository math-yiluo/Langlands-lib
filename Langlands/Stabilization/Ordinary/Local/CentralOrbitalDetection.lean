import Langlands.Endoscopy.Global.LocalOrbital
import Langlands.Endoscopy.Weighted.ShiftTransport
import Langlands.GroupScheme.IntegralModel

/-! # Detection of orbital germs by central perturbations -/

noncomputable section
open scoped CategoryTheory.MonObj
open Filter Topology MeasureTheory Langlands.Global Langlands.Endoscopy Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology
attribute [local instance high] TwistedSpace.quotientMeasurableSpace

variable {F : Type} [Field F] [NumberField F] {v : Place F} {H : LocalTestData v}

/-- Every index can be moved into `R` by an arbitrarily small central
translation, keeping its class invariant in a prescribed neighborhood. -/
def CentralApproach (H : LocalTestData v) {Y : Type s} [TopologicalSpace Y]
    (p : H.Index → Y) (R : Set H.Index) : Prop :=
  ∀ i (a : H.Reg i), ∀ U ∈ 𝓝 (1 : (H.C i).points), ∀ V ∈ 𝓝 (p ⟨i, a⟩),
    ∃ z ∈ U, (∀ x, Commute z x) ∧
      (∀ x, Commute (baseChangeSectionHom (toAlgebraicClosure (AtPlace F v)) (H.C i).G z) x) ∧
      ∃ b : H.Reg i, z * a.val = b.val ∧ (⟨i, b⟩ : H.Index) ∈ R ∧ p ⟨i, b⟩ ∈ V

/-- Classical orbital integral on the fixed quotient with translated argument. -/
def shiftedIntegral (m : H.Measures) (i : H.I) (a : H.Reg i) (f : H.Test)
    (z : (H.C i).points) : ℂ :=
  ∫ q, (H.ordinary i).orbitFunction a.val (fun y => H.eval i (z * y) f) q ∂m.quotient i a

/-- Continuity of translation at the identity for each fixed orbit and test. -/
def ShiftContinuous (m : H.Measures) : Prop :=
  ∀ i (a : H.Reg i) (f : H.Test), ContinuousAt (shiftedIntegral m i a f) 1

/-- A central approximation criterion at any place and the local constancy
giving the analytic hypothesis at finite places. -/
def CentralOrbitalDetectionStatement : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (v : Place F) (H : LocalTestData v)
    (m : H.Measures) (hc : m.Converges), m.Coherent → ShiftContinuous m →
    ∀ (Y : Type s) [TopologicalSpace Y] (p : H.Index → Y) (R : Set H.Index),
    CentralApproach H p R → ∀ c : Y,
      Detects (m.tests hc) (classFilter p c) R ∧
      ∀ T : ∀ i (a : H.Reg i), H.Representatives i a,
        Detects (m.stableTests hc T) (classFilter p c) R) ∧
  (∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F)
    (H : LocalTestData (Sum.inr w : Place F)) (m : H.Measures),
    (∀ i (f : H.Test), ∀ᶠ z in 𝓝 (1 : (H.C i).points),
      ∀ y, H.eval i (z * y) f = H.eval i y f) ∧ ShiftContinuous m)

end Langlands.Stabilization.Ordinary.Local
