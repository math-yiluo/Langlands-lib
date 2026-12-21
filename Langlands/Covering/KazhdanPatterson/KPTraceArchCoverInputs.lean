import Langlands.Covering.KazhdanPatterson.KPTraceSmoothCoverConvolution
import Langlands.Covering.KazhdanPatterson.KPTraceRealCoverPowers
import Langlands.Covering.KazhdanPatterson.KPTraceComplexCompact
import Langlands.Covering.KazhdanPatterson.KPArchComplexInput

/-! # Local smooth inputs and powers for archimedean covers -/

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Filter _root_.Topology KTheory NumberField WeilHilbertSymbol
open Langlands.Analysis Langlands.Global Langlands.GeneralLinear
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open NormalizedTwoCocycle.Extension (projection)
open KPArchRadial KPArchRadial.ComplexPlace
open scoped Matrix.Norms.Operator ContDiff CompactlySupported
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {c : ℤ} {v : NumberField.InfinitePlace K}
local notation "V" => KTheory.NumberFieldPlace K
local notation "w" => (Sum.inr v : KTheory.NumberFieldPlace K)

section General
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ r c)
local notation "B" => (NormalizedTwoCocycle.Extension (C.datum.localCocycle w))

/-- Compact symmetry, a common convolution scale, and smooth anti-genuine inputs at one place. -/
def ArchCoverPowersAt (v : NumberField.InfinitePlace K) [MeasurableSpace (C.datum.localCocycle (.inr v)).Extension]
    [@BorelSpace (C.datum.localCocycle (.inr v)).Extension (C.topology (.inr v)) _]
    (μ : Measure (C.datum.localCocycle (.inr v)).Extension)
    (f : ℕ → (C.datum.localCocycle (.inr v)).Extension → ℂ) : Prop :=
  letI := C.topology
  letI := C.group
  HasCompactPowers μ f ∧ ∀ j, kpTraceInputAt C.datum C.ε.val (.inr v) (f j)

theorem archCoverPowersAt_complex (hv : v.IsComplex) [MeasurableSpace (GeneralLinear r ℂ)]
    [BorelSpace (GeneralLinear r ℂ)] (ν : Measure (GeneralLinear r ℂ)) [ν.IsHaarMeasure]
    [MeasurableSpace B] (μ : Measure B) (R : ℝ) :
    letI := C.topology
    ∀ [BorelSpace B] [μ.IsHaarMeasure], C.ArchCoverPowersAt v μ (coverPower hv C ν R) := by
  let := C.topology
  have := C.group
  intro _ _
  obtain ⟨a,ha⟩ := coverPower_scaled hv C ν μ
  exact ⟨⟨coverPower_compactSymmetry hv C ν R 1, a, ha R⟩, coverPower_input hv C ν R⟩

theorem ArchCoverPowersAt.rescale [MeasurableSpace B] (μ : Measure B) (f : ℕ → B → ℂ)
    {d : ℝ} (hd : 0 < d) :
    letI := C.topology
    ∀ [BorelSpace B] [μ.IsHaarMeasure], C.ArchCoverPowersAt v μ f →
      C.ArchCoverPowersAt v μ (fun j x => (d : ℂ) * f j x) := by
  let := C.topology
  have := C.group
  intro _ _ h
  obtain ⟨_,_,_⟩ := kpTrace_place_topology K r w
  obtain ⟨_,_,_⟩ := kpTrace_local_cover_topology (C.datum.localCocycle w) (C.proj w)
  refine ⟨h.1.rescale hd,fun j => ?_⟩
  obtain ⟨hs,hc,hk,he⟩ := h.2 j
  refine ⟨?_,continuous_const.mul hc,hk.mul_left,fun z g => ?_⟩
  · rw [kpTraceSmoothAt] at hs ⊢
    intro g
    obtain ⟨F,hF,hF'⟩ := hs g
    refine ⟨_,(ArchimedeanGL.smoothFunctions K r).smul_mem (d : ℂ) hF,?_⟩
    filter_upwards [hF'] with y hy x hx using congrArg ((d : ℂ) * ·) (hy x hx)
  · dsimp only
    rw [he, mul_left_comm]

theorem archConvolution_of_powers (U : ℕ → ∀ i : V, (C.datum.localCocycle i).Extension → ℂ)
    [∀ i : V, MeasurableSpace (C.datum.localCocycle i).Extension]
    (μ : ∀ i : V, Measure (C.datum.localCocycle i).Extension) :
    letI := C.topology
    ∀ [∀ i : V, BorelSpace (C.datum.localCocycle i).Extension] [∀ i, IsHaarMeasure (μ i)],
      (∀ v : NumberField.InfinitePlace K, C.ArchCoverPowersAt v (μ (.inr v)) (fun j => U j (.inr v))) →
      ∀ j, kpTraceArchConvolution C.datum μ C.ε.val (U (j+1)) := by
  let := C.topology
  have := C.group
  intro _ _ h j v
  obtain ⟨_,_,_⟩ := kpTrace_place_topology K r (.inr v)
  obtain ⟨_,_,_⟩ := kpTrace_local_cover_topology (C.datum.localCocycle (.inr v)) (C.proj (.inr v))
  obtain ⟨⟨_,a,ha⟩,hi⟩ := h v
  refine ⟨_,_,hi 0,hi j,a,Complex.ofReal_ne_zero.mpr ha.1.ne',fun y => ?_⟩
  simpa only [zero_add] using ha.convolution 0 j y
end General

section Real
variable {hζ : (primitiveRoots 2 K).Nonempty} (C : KPTraceCoverData hζ r c) (hv : v.IsReal)
local notation "B" => (NormalizedTwoCocycle.Extension (C.datum.localCocycle w))
local notation "M" => Matrix (Fin r) (Fin r) ℝ
local notation "D" => (C.realPlaceSpinCover hv)

/-- Evaluate an infinite adele in real coordinates at the given place. -/
def realEvaluation : InfiniteAdeleRing K →+* ℝ :=
  (realPlaceRingEquiv hv).toRingHom.comp (kpInfiniteAdeleEval v)

theorem continuous_realEvaluation : Continuous (realEvaluation hv) :=
  (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).continuous.comp
    (continuous_kpInfiniteAdeleEval v)

theorem smoothAt_of_realCover (f : B → ℂ) : letI := C.topology
    SmoothOnRealCover (D).proj f → kpTraceSmoothAt C.datum w f := by
  let := C.topology
  have := C.group
  intro h
  rw [kpTraceSmoothAt]
  intro g
  obtain ⟨F,hF,he⟩ := h g
  have hd : ContDiff ℝ ∞ (fun X : M => F (((D).proj g).val * X)) :=
    hF.comp (contDiff_const.mul contDiff_id)
  refine ⟨_,mem_smoothFunctions_of_contDiff_map (realEvaluation hv) (continuous_realEvaluation hv) hd,?_⟩
  have ht : Tendsto (fun y : B => g * y) (𝓝 1) (𝓝 g) := by
    have hmul : Continuous (fun y : B => g * y) := continuous_const.mul continuous_id
    simpa only [mul_one] using hmul.tendsto 1
  filter_upwards [ht.eventually he] with y hy x hx
  rw [hy,map_mul,Units.val_mul,C.realPlaceSpinCover_proj hv y,hx]
  rfl

theorem archCoverPowersAt_real [NeZero r] [MeasurableSpace B] (μ : Measure B) {a : ℝ}
    (ha : 0 < a) (R : ℝ) :
    letI := C.topology
    letI := C.group
    ∀ [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B] [BorelSpace B]
      [μ.IsHaarMeasure] [μ.IsMulRightInvariant], C.ArchCoverPowersAt v μ ((D).spinPower μ a R) := by
  let := C.topology
  have := C.group
  intro _ _ _ _ _ _
  refine ⟨(D).spinPower_compact μ ha R,fun j => ?_⟩
  let f := compactlySupportedMulConvolutionPowers μ ((D).test (realTarget r R)) j
  exact ⟨C.smoothAt_of_realCover hv _ ((D).smoothOnRealCover_spinPower μ a R j),
    continuous_const.mul f.continuous, f.hasCompactSupport.mul_left,
    C.realPlaceSpinCover_genuine hv _ ((D).spinPower_radial μ a R j)⟩
end Real
end Langlands.KazhdanPatterson.KPTraceCoverData
