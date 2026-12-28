import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRepresentativePairing

/-! # Reflected tests on a common wall line from opposed quotient measures -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors Wall
open _root_.MeasureTheory _root_.MeasureTheory.Measure Filter
open scoped _root_.Topology ComplexConjugate

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {H : P.splitPart}

variable [MeasurableSpace Q.nilradicalSubgroup] [MeasurableSpace w.domain]
  [mη : MeasurableSpace w.inverseLift.domain] {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  {μ₀ : Measure Q.nilradicalSubgroup} [BorelSpace Q.nilradicalSubgroup] [IsHaarMeasure μ₀]
  {A : w.Continuation σ μ} {B : w.inverseLift.Continuation (w.act σ) η}
  {D : WallSpectrum} {p : ℂ → P.ComplexDual}

/-- Where the forward curve and the reflected reverse curve both belong to
the respective open domains of convergence. -/
def reflectedRegion (w : WeylLift P Q) [MeasurableSpace w.domain]
    [MeasurableSpace w.inverseLift.domain] (μ : Measure w.domain)
    (η : Measure w.inverseLift.domain) (p : ℂ → P.ComplexDual) : Set ℂ :=
  (p ⁻¹' interior {ν | Integrable (w.weight ν) μ}) ∩
    ((fun z => w.parameter (p (-conj z))) ⁻¹' interior {ν | Integrable (w.inverseLift.weight ν) η})

omit [MeasurableSpace Q.nilradicalSubgroup] [BorelSpace Q.nilradicalSubgroup] in
theorem CommonLine.isOpen_reflectedRegion (hp : CommonLine A B H p) :
    IsOpen (w.reflectedRegion μ η p) :=
  (isOpen_interior.preimage hp.forward.1.continuous).inter
    (isOpen_interior.preimage (hp.backward.1.continuous.comp Complex.continuous_conj.neg))

set_option maxHeartbeats 800000 in
/-- Agreement of the forward parameters only on `H` suffices, even for a curve
which is not preserved by reflection on the full dual. -/
theorem OpposedMeasures.reflected (h : w.OpposedMeasures μ₀ μ η) (hw : w.rep ∈ R.maximalCompact)
    (hr : ∀ X, P.rho (w.split X) = -Q.rho X) (hσ : σ.IsUnitary) (hf : w.HeightAlong H)
    (hp : CommonLine A B H p) {z : ℂ} (hz₀ : z ∈ w.reflectedRegion μ η p) :
    ReflectedPairing (fun u => A.value (p u))
      (fun u => w.returning (B.value (w.parameter (p u)))) z := by
  intro x y
  obtain ⟨ha, hb⟩ := hz₀
  let ν := P.hermitianDualExponent (p (-conj z))
  have he : p z H = ν H := by simp [ν, hp.eval]
  have hi : ν ∈ interior {s | Integrable (w.weight s) μ} := by
    rw [← shiftedRegion_zero]
    exact hf.mem_initial he (by rw [shiftedRegion_zero]; exact ha)
  have hz : ∀ X, p (-conj z) X = -conj (ν X) := by
    intro X
    simp [ν]
  rw [hf.inPicture_eq he (A.realizes_value ha) (A.realizes_value hi) x y]
  exact h.paired hw hr hσ hz (interior_subset (s := {s | Integrable (w.weight s) μ}) hi)
    (interior_subset (s := {s | Integrable (w.inverseLift.weight s) η}) hb)
    (A.realizes_value hi) (B.realizes_value hb) x y

variable [BorelSpace w.domain] [BorelSpace w.inverseLift.domain]
  [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η]

omit [MeasurableSpace Q.nilradicalSubgroup] [BorelSpace Q.nilradicalSubgroup] in
theorem CommonLine.nonempty_reflectedRegion (hp : CommonLine A B H p)
    (hμ : w.MeasureLaw μ) (hη : w.inverseLift.MeasureLaw η)
    (hf : w.HeightAlong H) (hb : w.inverseLift.HeightAlong (w.split.symm H)) :
    (w.reflectedRegion μ η p).Nonempty := by
  obtain ⟨t, ht⟩ := hp.overlap hμ hη w.hasOppositeRepresentatives
    w.inverseLift.hasOppositeRepresentatives hf hb
  exact ⟨t, ht.self_of_nhds⟩

set_option maxHeartbeats 800000 in
/-- The two product tests and the measure laws suffice to supply the reflected germ. -/
theorem OpposedMeasures.reflectedTests (h : w.OpposedMeasures μ₀ μ η) (hw : w.rep ∈ R.maximalCompact)
    (hr : ∀ X, P.rho (w.split X) = -Q.rho X) (hσ : σ.IsUnitary)
    (hμ : w.MeasureLaw μ) (hη : w.inverseLift.MeasureLaw η)
    (hf : w.HeightAlong H) (hb : w.inverseLift.HeightAlong (w.split.symm H))
    (hp : LineTests A B D H p) : w.ReflectedTests σ μ D H := by
  have eq : mη = borel w.inverseLift.domain := BorelSpace.measurable_eq
  subst mη
  let _ : MeasurableSpace w.inverseLift.domain := borel _
  obtain ⟨t, ht⟩ := hp.line.nonempty_reflectedRegion hμ hη hf hb
  refine ⟨η, A, B, p, hp, t, ?_⟩
  filter_upwards [(hp.line.isOpen_reflectedRegion.eventually_mem ht).filter_mono
    nhdsWithin_le_nhds] with z hz
  exact h.reflected hw hr hσ hf hp.line hz

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
