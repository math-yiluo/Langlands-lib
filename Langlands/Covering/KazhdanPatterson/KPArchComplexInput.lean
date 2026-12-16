import Langlands.Covering.KazhdanPatterson.KPArchSmoothPowers
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceSmooth
import Langlands.Covering.KazhdanPatterson.KPTraceArchConvolution

/-! # Smooth local trace inputs at a complex place -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson.KPArchRadial.ComplexPlace
open KTheory NumberField Langlands.Global Langlands.GeneralLinear Langlands.Analysis
open _root_.MeasureTheory _root_.MeasureTheory.Measure Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical Matrix.Norms.Operator CompactlySupported ContDiff
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {v : NumberField.InfinitePlace K} (hv : v.IsComplex)
  {r n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
local notation "w" => (Sum.inr v : KTheory.NumberFieldPlace K)
local notation "L" => Langlands.GeneralLinear r (placeCompletion K w)
local notation "G" => Langlands.GeneralLinear r ℂ
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "S" => C.datum.localCocycle w
local notation "E" => (S).Extension
local notation "e" => linearModel hv r
local notation "P" => project hv C
local notation "χ" => phase hv C

/-- Evaluation of an infinite adele in the chosen complex coordinate. -/
def complexEvaluation : InfiniteAdeleRing K →+* ℂ :=
  (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).toRingHom.comp (kpInfiniteAdeleEval v)

theorem continuous_complexEvaluation : Continuous (complexEvaluation hv) :=
  (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).continuous.comp
    (continuous_kpInfiniteAdeleEval v)

theorem smooth_linearModel {f : G → ℂ} (hf : SmoothRestriction f) :
    (fun x : InfiniteAdelicGL K r => f (e (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x))) ∈
      ArchimedeanGL.smoothFunctions K r := by
  obtain ⟨F, hF, hres⟩ := hf
  simp only [hres]
  exact mem_smoothFunctions_of_contDiff_map (complexEvaluation hv) (continuous_complexEvaluation hv) hF

theorem coverTest_input {f : G → ℂ} (hf : SmoothRestriction f) (hc : HasCompactSupport f) :
    letI := C.topology
    kpTraceInputAt C.datum C.ε.val w (coverTest hv C f) := by
  let := C.topology
  obtain ⟨F, hF, hres⟩ := hf
  have hcont : Continuous f := (funext hres).symm ▸ hF.continuous.comp Units.continuous_val
  refine ⟨?_, continuous_coverTest hv C hcont, compact_coverTest hv C hc, coverTest_anti hv C f⟩
  rw [kpTraceSmoothAt]
  intro g
  have hd : ContDiff ℝ ∞ (fun X : M => (χ g : ℂ) * F ((P g).val * X)) :=
    contDiff_const.mul (hF.comp (contDiff_const.mul contDiff_id))
  refine ⟨_, mem_smoothFunctions_of_contDiff_map (complexEvaluation hv)
    (continuous_complexEvaluation hv) hd, ?_⟩
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (locallyConstant_phase hv C) 1]
    with y hy x hx
  rw [coverTest, map_mul, hy, map_one, mul_one, map_mul, hres]
  change (χ g : ℂ) * F ((P g).val * (e (projection S y)).val) = _
  rw [hx]
  rfl

private instance : SecondCountableTopology G :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

variable [MeasurableSpace (Langlands.GeneralLinear r ℂ)] [BorelSpace (Langlands.GeneralLinear r ℂ)]
  (μ : Measure (Langlands.GeneralLinear r ℂ)) [IsHaarMeasure μ]
local notation "PowTest" => compactlySupportedMulConvolutionPowers μ

theorem linearPower_input (n : ℕ) [NeZero n] (R : ℝ) (j : ℕ) :
    Continuous (linearPower hv μ n R j) ∧ HasCompactSupport (linearPower hv μ n R j) ∧
    (fun x : InfiniteAdelicGL K r => linearPower hv μ n R j
      (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x)) ∈ ArchimedeanGL.smoothFunctions K r := by
  let f := PowTest (radialSource r (NeZero.pos n) R) j
  exact ⟨f.continuous.comp (e).continuous, f.hasCompactSupport.comp_homeomorph (e).toHomeomorph,
    smooth_linearModel hv ((smoothRestriction_radialSource (r := r) (NeZero.pos n) R).powers μ j)⟩

theorem coverPower_input (R : ℝ) (j : ℕ) :
    letI := C.topology
    kpTraceInputAt C.datum C.ε.val w (coverPower hv C μ R j) := by
  let f := PowTest (radialTarget r R) j
  apply coverTest_input hv C
  · obtain ⟨F, hF, hres⟩ := (smoothRestriction_radialTarget (r := r) R).powers μ j
    exact ⟨fun X => ((n : ℂ) ^ r)⁻¹ ^ j * F X, contDiff_const.mul hF,
      fun g => congrArg (((n : ℂ) ^ r)⁻¹ ^ j * ·) (hres g)⟩
  · exact f.hasCompactSupport.mul_left (f := fun _ => ((n : ℂ) ^ r)⁻¹ ^ j)

end Langlands.KazhdanPatterson.KPArchRadial.ComplexPlace
