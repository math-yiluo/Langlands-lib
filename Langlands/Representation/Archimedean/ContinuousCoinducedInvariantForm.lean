import Langlands.Analysis.Local.ModularQuotientAveraging
import Langlands.Representation.Archimedean.ContinuousCoinducedCompactPicture
import Langlands.Representation.Unitary.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # The invariant form of continuous coinduction -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open MeasureTheory MeasureTheory.Measure ContRepresentation Langlands.QuotientIntegration
open scoped ENNReal NNReal InnerProductSpace Topology

variable {G : Type*} [Group G] [TopologicalSpace G] {P : Subgroup G}

section NormalizingWeight

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace P] [BorelSpace P]

/-- In a compact factorization `G = PK`, a continuous normalizing weight for the
right Haar measure on `P` can be chosen compactly supported on `G`. -/
theorem exists_hasCompactSupport_normalizingWeight {K : Subgroup G}
    (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
    (hPK : Function.Surjective fun a : P × K => (a.1 : G) * (a.2 : G))
    (μP : Measure P) [μP.IsHaarMeasure] :
    ∃ b : C(G, ℝ≥0), HasCompactSupport b ∧
      IsNormalizingFunction P μP.inv (fun x => (b x : ℝ≥0∞)) := by
  obtain ⟨b, hb, hnorm, hcompact⟩ :=
    exists_continuous_isNormalizingFunction P hP μP.inv
  obtain ⟨S, hS, hmem⟩ := hcompact (K : Set G) hK
  refine ⟨⟨b, hb⟩, HasCompactSupport.intro hS (fun g hg => ?_), hnorm⟩
  obtain ⟨⟨p, k⟩, rfl⟩ := hPK g
  exact not_ne_iff.mp (fun h => hg (hmem p k k.property h))

end NormalizingWeight

section WeightedL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : ContRepresentation ℂ P V)
  (b : C(G, ℝ≥0)) (hb : HasCompactSupport b)

local notation "φ" => subgroupSubtypeHom P
local notation "Sections" => π.coindV φ
local notation "A" => π.coind φ

private def weightedSection (f : Sections) (x : G) : V :=
  Real.sqrt (b x : ℝ) • f.val x

private theorem continuous_weightedSection (f : Sections) :
    Continuous (weightedSection π b f) :=
  (Real.continuous_sqrt.comp (NNReal.continuous_coe.comp b.continuous)).smul f.val.continuous

variable [T2Space G] [MeasurableSpace G] [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure]

include hb in
private theorem memLp_weightedSection (f : Sections) :
    MemLp (weightedSection π b f) 2 μG := by
  apply (continuous_weightedSection π b f).memLp_of_hasCompactSupport
  refine HasCompactSupport.intro hb fun x hx => ?_
  have hz : b x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp [weightedSection, hz]

/-- Multiply a continuous section by the square root of the weight and take
its class in the ambient `L²` space. -/
def coinducedWeightedL2 : Sections →ₗ[ℂ] Lp V 2 μG where
  toFun f := (memLp_weightedSection π b hb μG f).toLp (weightedSection π b f)
  map_add' f g := by
    rw [← MemLp.toLp_add (memLp_weightedSection π b hb μG f) (memLp_weightedSection π b hb μG g)]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun x => smul_add _ (f.val x) (g.val x)
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul c (memLp_weightedSection π b hb μG f)]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun x => smul_comm (Real.sqrt (b x : ℝ)) c (f.val x)

/-- The `L²` section map is continuous for the compact-open topology. -/
theorem continuous_coinducedWeightedL2 :
    Continuous (coinducedWeightedL2 π b hb μG) := by
  let S := tsupport b
  let : CompactSpace S := isCompact_iff_compactSpace.mp hb
  let R : Sections →L[ℂ] C(S, V) :=
    (ContinuousMap.compCLM ℂ V ⟨Subtype.val, continuous_subtype_val⟩).comp (Sections).subtypeL
  let root (x : G) := Real.sqrt (b x : ℝ)
  have hr : Continuous root := Real.continuous_sqrt.comp (NNReal.continuous_coe.comp b.continuous)
  have hroot : MemLp root 2 μG := hr.memLp_of_hasCompactSupport <|
    HasCompactSupport.intro hb fun x hx => by
      have hz : b x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [root, hz]
  let w := hroot.toLp root
  have hbound (f : Sections) : ‖coinducedWeightedL2 π b hb μG f‖ ≤ ‖R f‖ * ‖w‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(memLp_weightedSection π b hb μG f).coeFn_toLp, hroot.coeFn_toLp] with x hf hw
    change (coinducedWeightedL2 π b hb μG f) x = weightedSection π b f x at hf
    change w x = root x at hw
    rw [hf, hw]
    change ‖root x • f.val x‖ ≤ ‖R f‖ * ‖root x‖
    rw [norm_smul, mul_comm ‖R f‖]
    by_cases hx : x ∈ S
    · exact mul_le_mul_of_nonneg_left ((R f).norm_coe_le_norm ⟨x, hx⟩) (norm_nonneg _)
    · have hz : b x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [root, hz]
  apply continuous_of_continuousAt_zero (coinducedWeightedL2 π b hb μG)
  change Filter.Tendsto _ (𝓝 0) (𝓝 (coinducedWeightedL2 π b hb μG 0))
  rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Filter.Tendsto (fun f => ‖R f‖ * ‖w‖) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero, norm_zero, zero_mul] using (R.continuous.norm.mul_const ‖w‖).tendsto
      (0 : Sections)
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall hbound) hlim

variable [MeasurableSpace P] (μP : Measure P)
  (hnorm : IsNormalizingFunction P μP.inv fun x => (b x : ℝ≥0∞))

include hnorm in
theorem coinducedWeightedL2_injective :
    Function.Injective (coinducedWeightedL2 π b hb μG) := by
  intro f g h
  have hw : weightedSection π b f = weightedSection π b g :=
    ((continuous_weightedSection π b f).ae_eq_iff_eq μG (continuous_weightedSection π b g)).mp
      ((MemLp.toLp_eq_toLp_iff (memLp_weightedSection π b hb μG f)
        (memLp_weightedSection π b hb μG g)).mp h)
  apply Subtype.ext
  ext x
  have hex : ∃ p : P, b (p.val * x) ≠ 0 := by
    by_contra! hzero
    have h := hnorm.lintegral_eq_one x
    simp [hzero] at h
  obtain ⟨p, hp⟩ := hex
  have he := congrFun hw (p.val * x)
  change Real.sqrt (b (p.val * x) : ℝ) • f.val (p.val * x) =
    Real.sqrt (b (p.val * x) : ℝ) • g.val (p.val * x) at he
  have hs : Real.sqrt (b (p.val * x) : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp))
  have he' := smul_right_injective V hs he
  change f.val (φ p * x) = g.val (φ p * x) at he'
  rw [f.property p x, g.property p x] at he'
  have hcancel (v : V) : π p⁻¹ (π p v) = v := by
    change (π p⁻¹ * π p) v = v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  simpa only [hcancel] using congrArg (π p⁻¹) he'

private def sectionSquareNorm (f : Sections) (x : G) : ℝ≥0∞ :=
  ENNReal.ofReal (‖f.val x‖ ^ 2)

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace P] in
private theorem weightedSection_enorm_rpow (f : Sections) (x : G) :
    ‖weightedSection π b f x‖ₑ ^ (2 : ℝ) = (b x : ℝ≥0∞) * sectionSquareNorm π f x := by
  have hs : ‖weightedSection π b f x‖ ^ 2 = (b x : ℝ) * ‖f.val x‖ ^ 2 := by
    rw [weightedSection, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), hs, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal]
  rfl

omit [MeasurableSpace P] in
theorem norm_coinducedWeightedL2 (f : Sections) :
    ‖coinducedWeightedL2 π b hb μG f‖ =
      ((∫⁻ x, (b x : ℝ≥0∞) * sectionSquareNorm π f x ∂μG) ^ (1 / (2 : ℝ))).toReal := by
  change ‖(memLp_weightedSection π b hb μG f).toLp (weightedSection π b f)‖ = _
  rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (memLp_weightedSection π b hb μG f).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, weightedSection_enorm_rpow]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace P] [BorelSpace P] [μP.IsHaarMeasure] [μG.IsMulRightInvariant]
  (hmod : ∀ (p : P) (v : V), ‖π p v‖ ^ 2 = (modularCharacter p : ℝ) * ‖v‖ ^ 2)

include hnorm hmod in
private theorem norm_coinducedWeightedL2_action (g : G) (f : Sections) :
    ‖coinducedWeightedL2 π b hb μG (A g f)‖ = ‖coinducedWeightedL2 π b hb μG f‖ := by
  rw [norm_coinducedWeightedL2, norm_coinducedWeightedL2]
  have hm : Measurable (sectionSquareNorm π f) :=
    (ENNReal.continuous_ofReal.comp (f.val.continuous.norm.pow 2)).measurable
  have heq : ∀ (p : P) (x : G),
      sectionSquareNorm π f (p.val * x) = (modularCharacter p : ℝ≥0∞) * sectionSquareNorm π f x := by
    intro p x
    change ENNReal.ofReal (‖f.val (φ p * x)‖ ^ 2) = _
    rw [f.property p x, hmod p, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rfl
  exact congrArg (fun t : ℝ≥0∞ => (t ^ (1 / (2 : ℝ))).toReal)
    (lintegral_modularEquivariant_mul_right P μG μP hm heq hnorm g)

/-- When the inducing action scales squared norms by the subgroup modular
character, the weighted `L²` inner product is a definite invariant form on the
continuous coinduced representation. -/
def coinducedInvariantPositiveForm : InvariantPositiveForm (A).toRepresentation where
  inner f h := ⟪coinducedWeightedL2 π b hb μG f, coinducedWeightedL2 π b hb μG h⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _
  re_inner_nonneg _ := inner_self_nonneg
  add_left _ _ _ := by simp [inner_add_left]
  smul_left _ _ _ := by simp [inner_smul_left]
  definite f hf := (coinducedWeightedL2_injective π b hb μG μP hnorm) <| by
    simpa using inner_self_eq_zero.mp hf
  invariant g f h := by
    change ⟪coinducedWeightedL2 π b hb μG (A g f), coinducedWeightedL2 π b hb μG (A g h)⟫_ℂ =
      ⟪coinducedWeightedL2 π b hb μG f, coinducedWeightedL2 π b hb μG h⟫_ℂ
    rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
    simp only [← map_add, ← map_sub, ← map_smul, norm_coinducedWeightedL2_action π b hb μG μP hnorm hmod]

end WeightedL2

end Langlands.Archimedean
