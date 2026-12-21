import Langlands.Covering.KazhdanPatterson.KPTraceArchCoverInputs
import Langlands.Covering.KazhdanPatterson.KPTraceBiinvariantBumps

/-! # Linear factors for the degree-two comparison at infinity -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Global GeneralLinear Langlands.Analysis
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open KPTraceCoverData ComplexPlace
open scoped Classical Matrix.Norms.Operator CompactlySupported ContDiff ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {v : NumberField.InfinitePlace K}
local notation "L" => (GeneralLinear r (placeCompletion K (.inr v)))
local notation "G" => (GeneralLinear r ℝ)
local notation "M" => (Matrix (Fin r) (Fin r) ℝ)
private instance : SecondCountableTopology G :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

variable (hv : v.IsReal) [MeasurableSpace (GeneralLinear r ℝ)] [BorelSpace (GeneralLinear r ℝ)]
  (μ : Measure (GeneralLinear r ℝ)) [μ.IsHaarMeasure]

local notation "e" => (realLinearModel hv r)

/-- Linear power in real coordinates, with one more factor than the index. -/
def realLinearPower (R : ℝ) (j : ℕ) (x : L) : ℂ :=
  compactlySupportedMulConvolutionPowers μ (realSource r R) j (realLinearModel hv r x)

theorem realLinearPower_extension (R : ℝ) (j : ℕ) :
    ∃ F : M → ℂ, ContDiff ℝ ∞ F ∧ ∀ g : G,
      compactlySupportedMulConvolutionPowers μ (realSource r R) j g = F g.val := by
  induction j with
  | zero =>
    let A : M →L[ℝ] Matrix (Fin r) (Fin r) ℂ :=
      LinearMap.toContinuousLinearMap (Complex.ofRealCLM.toLinearMap.mapMatrix)
    exact ⟨_, (contDiff_realSourceMatrix R).comp A.contDiff, fun _ => rfl⟩
  | succ j ih =>
    obtain ⟨F,hF,he⟩ := ih
    let f := realSource r R
    let A : G → M →L[ℝ] M := fun y => ContinuousLinearMap.mul ℝ M (y⁻¹).val
    have hA : Continuous A := (ContinuousLinearMap.mul ℝ M).continuous.comp
      (Units.continuous_val.comp continuous_inv)
    have hd := (compactLinearParameterIntegral G M M μ (tsupport f)
      f.hasCompactSupport.isCompact Set.univ isOpen_univ Set.univ isOpen_univ f f.continuous
      A hA F hF.contDiffOn (fun _ _ _ _ => Set.mem_univ _)).1
    refine ⟨_, contDiffOn_univ.mp hd, fun g => ?_⟩
    rw [compactlySupportedMulConvolutionPowers, compactlySupportedMulConvolution_apply,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_congr_ae
      filter_upwards with y
      rw [he]
      rfl
    · intro y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

theorem realLinearPower_input (R : ℝ) (j : ℕ) :
    Continuous (realLinearPower hv μ R j) ∧ HasCompactSupport (realLinearPower hv μ R j) ∧
    (fun x : InfiniteAdelicGL K r => realLinearPower hv μ R j
      (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x)) ∈ ArchimedeanGL.smoothFunctions K r := by
  let f := compactlySupportedMulConvolutionPowers μ (realSource r R) j
  refine ⟨f.continuous.comp (e).continuous, f.hasCompactSupport.comp_homeomorph (e).toHomeomorph, ?_⟩
  obtain ⟨F,hF,he⟩ := realLinearPower_extension μ R j
  simp only [realLinearPower,he]
  exact mem_smoothFunctions_of_contDiff_map (realEvaluation hv) (continuous_realEvaluation hv) hF

theorem realLinearPower_scaled [MeasurableSpace L] [BorelSpace L] (η : Measure L) [IsHaarMeasure η] :
    ∃ a : ℝ, ∀ R, IsScaledPowerFamily η (realLinearPower hv μ R) a := by
  let : T2Space L := (e).toHomeomorph.isEmbedding.t2Space
  let : LocallyCompactSpace L := (e).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let : SecondCountableTopology L := (e).toHomeomorph.secondCountableTopology
  let p := (e).toMonoidHom
  obtain ⟨a,ha,h⟩ := exists_power_scale p η μ (e).toHomeomorph.isProperMap (e).surjective
  refine ⟨a, fun R => ?_⟩
  let f := realSource r R
  have he (g : C_c(G, ℂ)) : twistedPullback p 1 g = fun x => g (e x) := by
    funext x
    simp only [twistedPullback, MonoidHom.one_apply, Units.val_one, one_mul]
    rfl
  have hc : Continuous (twistedPullback p 1 f) := by
    rw [he]
    exact f.continuous.comp (e).continuous
  have hs : HasCompactSupport (twistedPullback p 1 f) := by
    rw [he]
    exact f.hasCompactSupport.comp_homeomorph (e).toHomeomorph
  specialize h 1 f hc hs
  rw [he] at hc hs h
  refine ⟨ha, hc, hs, fun x => ?_, fun j => ?_⟩
  · change realSource r R (e x⁻¹) = conj (realSource r R (e x))
    rw [map_inv,realSource_inv]
    exact (Complex.conj_eq_iff_im.mpr (realSource_nonneg R (e x)).2).symm
  · funext x
    specialize h j x
    rw [he] at h
    exact h

variable [MeasurableSpace (GeneralLinear r ℂ)] [BorelSpace (GeneralLinear r ℂ)]
  (ν : Measure (GeneralLinear r ℂ)) [IsHaarMeasure ν]

/-- At an infinite place take the powers of the real or complex source as appropriate. -/
def doubleLinearPower (v : NumberField.InfinitePlace K) (R : ℝ) :
    ℕ → GeneralLinear r (placeCompletion K (.inr v)) → ℂ :=
  if h : v.IsReal then realLinearPower h μ R
  else linearPower (InfinitePlace.not_isReal_iff_isComplex.mp h) ν 2 R

theorem doubleLinearPower_real (h : v.IsReal) (R : ℝ) :
    doubleLinearPower μ ν v R = realLinearPower h μ R := dite_eq_left h

theorem doubleLinearPower_complex (h : v.IsComplex) (R : ℝ) :
    doubleLinearPower μ ν v R = linearPower h ν 2 R :=
  dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr h)

theorem doubleLinearPower_input (v : NumberField.InfinitePlace K) (R : ℝ) (j : ℕ) :
    Continuous (doubleLinearPower μ ν v R j) ∧ HasCompactSupport (doubleLinearPower μ ν v R j) ∧
    (fun x : InfiniteAdelicGL K r => doubleLinearPower μ ν v R j
      (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x)) ∈ ArchimedeanGL.smoothFunctions K r := by
  unfold doubleLinearPower
  split
  · exact realLinearPower_input _ μ R j
  · exact linearPower_input _ ν 2 R j

theorem doubleLinearPower_scaled (v : NumberField.InfinitePlace K)
    [MeasurableSpace (GeneralLinear r (placeCompletion K (.inr v)))]
    [BorelSpace (GeneralLinear r (placeCompletion K (.inr v)))]
    (η : Measure (GeneralLinear r (placeCompletion K (.inr v)))) [IsHaarMeasure η] :
    ∃ a : ℝ, ∀ R, IsScaledPowerFamily η (doubleLinearPower μ ν v R) a := by
  by_cases h : v.IsReal
  · simp only [doubleLinearPower_real μ ν h]
    exact realLinearPower_scaled h μ η
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp h
    simp only [doubleLinearPower_complex μ ν hc]
    exact linearPower_scaled hc ν η 2

end Langlands.KazhdanPatterson.KPArchRadial
