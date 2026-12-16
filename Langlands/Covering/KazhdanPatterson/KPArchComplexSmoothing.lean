import Langlands.Covering.KazhdanPatterson.KPArchComplexConvolution
import Langlands.Covering.KazhdanPatterson.KPArchComplexPowerMatch

/-! # Smoothing families for the matching tests at a complex place -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.Analysis Langlands.Hecke Langlands.TraceFormula
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical CompactlySupported ComplexConjugate Matrix.Norms.Operator

section Family
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]

/-- A self-adjoint initial test and its positive convolution powers, allowing
one fixed positive normalization factor per convolution. -/
def IsScaledPowerFamily (m : Measure H) (f : ℕ → H → ℂ) (a : ℝ) : Prop :=
  0 < a ∧ Continuous (f 0) ∧ HasCompactSupport (f 0) ∧ (∀ x, f 0 x⁻¹ = conj (f 0 x)) ∧
  ∀ j, positiveConvolutionPower m (f 0) j = (a : ℂ) ^ j • f j

theorem IsScaledPowerFamily.convolution {m : Measure H} [IsHaarMeasure m]
    {f : ℕ → H → ℂ} {a : ℝ} (hf : IsScaledPowerFamily m f a) (i j : ℕ) (x : H) :
    convolutionIntegral m (f i) (f j) x = a * f (i+j+1) x := by
  obtain ⟨ha,hc,hs,_,he⟩ := hf
  have h := congrFun (convolutionIntegral_positiveConvolutionPower m hc hs i j) x
  rw [he, he, he] at h
  have hmul : convolutionIntegral m ((a : ℂ)^i • f i) ((a : ℂ)^j • f j) x =
      (a : ℂ)^(i+j) * convolutionIntegral m (f i) (f j) x := by
    rw [convolutionIntegral, convolutionIntegral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [Pi.smul_apply, smul_eq_mul, pow_add]
    ring
  rw [hmul, Pi.smul_apply, smul_eq_mul, pow_succ, mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne')) h
end Family

namespace ComplexPlace
open KTheory NumberField Set _root_.Topology TopologicalSpace
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {v : InfinitePlace K} (hv : v.IsComplex)
  {r n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "L" => Langlands.GeneralLinear r (placeCompletion K w)
local notation "G" => Langlands.GeneralLinear r ℂ
local notation "S" => C.datum.localCocycle w
local notation "E" => (S).Extension
local notation "e" => linearModel hv r
local notation "P" => project hv C
local notation "χ" => phase hv C

private instance : SecondCountableTopology G :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

include hv in
theorem cover_topology : letI := C.topology w
    T2Space E ∧ LocallyCompactSpace E ∧ SecondCountableTopology E := by
  let := C.topology w
  let := C.group w
  have h := project_local hv C
  refine ⟨t2Space_of_group_local_homeomorph h, ?_, ?_⟩
  · refine ⟨fun x V hV => ?_⟩
    obtain ⟨d, hx, _⟩ := h x
    have : LocallyCompactSpace d.target := d.open_target.locallyCompactSpace
    have : LocallyCompactSpace d.source :=
      d.toHomeomorphSourceTarget.locallyCompactSpace_iff.mpr inferInstance
    have hpre : Subtype.val ⁻¹' V ∈ 𝓝 (⟨x, hx⟩ : d.source) :=
      continuous_subtype_val.continuousAt hV
    obtain ⟨D, hDx, hDV, hD⟩ := local_compact_nhds hpre
    exact ⟨Subtype.val '' D, d.open_source.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hDx,
      Set.image_subset_iff.mpr hDV, hD.image continuous_subtype_val⟩
  · let : SigmaCompactSpace E :=
      ⟨⟨fun j => (P) ⁻¹' compactCovering G j,
        fun j => (project_proper hv C).isCompact_preimage (isCompact_compactCovering G j),
        by rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩⟩
    choose d hd _ using h
    obtain ⟨I, hI, hcov⟩ := isLindelof_univ.elim_countable_subcover
      (fun x => (d x).source) (fun x => (d x).open_source)
      (fun x _ => mem_iUnion.mpr ⟨x, hd x⟩)
    let : Countable I := hI.to_subtype
    let : ∀ i : I, SecondCountableTopology (d i.val).source :=
      fun i => (d i.val).toHomeomorphSourceTarget.secondCountableTopology
    refine TopologicalSpace.secondCountableTopology_of_countable_cover
      (U := fun i : I => (d i.val).source) (fun i => (d i.val).open_source) ?_
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (mem_univ x))
    obtain ⟨hiI, hx⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hiI⟩, hx⟩

variable [MeasurableSpace (Langlands.GeneralLinear r ℂ)] [BorelSpace (Langlands.GeneralLinear r ℂ)]
  (μ : Measure (Langlands.GeneralLinear r ℂ)) [IsHaarMeasure μ]

theorem linearPower_zero (n : ℕ) [NeZero n] (R : ℝ) (x : L) :
    linearPower hv μ n R 0 x = weightedRadialCutoff n R (e x).val := rfl

theorem coverPower_zero (R : ℝ) (x : E) :
    coverPower hv C μ R 0 x = (χ x : ℂ) * radialCutoff 1 R (P x).val := by
  rw [coverPower, coverTest, pow_zero, one_mul]
  rfl

theorem linearPower_selfAdjoint (n : ℕ) [NeZero n] (R : ℝ) (x : L) :
    linearPower hv μ n R 0 x⁻¹ = conj (linearPower hv μ n R 0 x) := by
  rw [linearPower_zero, linearPower_zero, map_inv, Matrix.coe_units_inv,
    weightedRadialCutoff_inv (NeZero.pos n) R (e x).isUnit]
  exact (Complex.conj_eq_iff_im.mpr (weightedRadialCutoff_nonneg (NeZero.pos n) R (e x).isUnit).2).symm

theorem coverPower_selfAdjoint (R : ℝ) (x : E) :
    coverPower hv C μ R 0 x⁻¹ = conj (coverPower hv C μ R 0 x) := by
  have hpow : (χ x : ℂ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, phase_power, Units.val_one]
  rw [coverPower_zero, coverPower_zero, map_mul, map_inv, map_inv, Matrix.coe_units_inv,
    radialCutoff_inv 1 R (P x).isUnit,
    Complex.conj_eq_iff_im.mpr (radialCutoff_nonneg 1 R (P x).isUnit).2,
    Units.val_inv_eq_inv_val, Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hpow (NeZero.ne n))]

/-- The linear powers have the same normalization for all radii. -/
theorem linearPower_scaled [MeasurableSpace L] [BorelSpace L] (η : Measure L) [IsHaarMeasure η]
    (n : ℕ) [NeZero n] :
    ∃ a : ℝ, ∀ R, IsScaledPowerFamily η (linearPower hv μ n R) a := by
  let : T2Space L := (e).toHomeomorph.isEmbedding.t2Space
  let : LocallyCompactSpace L := (e).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let : SecondCountableTopology L := (e).toHomeomorph.secondCountableTopology
  let p := (e).toMonoidHom
  obtain ⟨a,ha,h⟩ := exists_power_scale p η μ (e).toHomeomorph.isProperMap (e).surjective
  refine ⟨a, fun R => ?_⟩
  let f := radialSource r (NeZero.pos n) R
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
  refine ⟨ha, hc, hs, linearPower_selfAdjoint hv μ n R, fun j => ?_⟩
  funext x
  specialize h j x
  rw [he] at h
  exact h

/-- The cover scale includes the dilation factor `n^r` as well as the
change of Haar measure. It is independent of the radius. -/
theorem coverPower_scaled [MeasurableSpace E] (m : Measure E) :
    letI := C.topology w
    letI := C.group w
    ∀ [BorelSpace E] [IsHaarMeasure m], ∃ b : ℝ, ∀ R, IsScaledPowerFamily m (coverPower hv C μ R) b := by
  let := C.topology w
  let := C.group w
  intro _ _
  obtain ⟨_,_,_⟩ := cover_topology hv C
  obtain ⟨a,ha,h⟩ := exists_power_scale (P) m μ (project_proper hv C) (project_surjective hv C)
  refine ⟨a * n^r, fun R => ?_⟩
  let f := radialTarget r R
  have hc : Continuous (twistedPullback (P) (χ) f) := continuous_coverTest hv C f.continuous
  have hs : HasCompactSupport (twistedPullback (P) (χ) f) := compact_coverTest hv C f.hasCompactSupport
  have he : coverPower hv C μ R 0 = twistedPullback (P) (χ) f := by
    funext x
    exact coverPower_zero hv C μ R x
  have hn0 := NeZero.pos n
  refine ⟨by positivity, he.symm ▸ hc, he.symm ▸ hs, coverPower_selfAdjoint hv C μ R, fun j => ?_⟩
  funext x
  rw [he, h (χ) f hc hs, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, mul_pow, coverPower, coverTest, twistedPullback, inv_pow]
  have hn : ((n : ℂ)^r)^j ≠ 0 := pow_ne_zero j (pow_ne_zero r (Nat.cast_ne_zero.mpr hn0.ne'))
  dsimp only [f]
  field_simp

end ComplexPlace
end Langlands.KazhdanPatterson.KPArchRadial
