import Langlands.Representation.RealReductive.SphericalXiLocalization
import Langlands.Representation.RealReductive.ParabolicInducingSliceHaar
import Langlands.Representation.RealReductive.ParabolicLeviSliceCoordinates
import Langlands.Representation.RealReductive.ParabolicSphericalInductionProof
import Langlands.Representation.RealReductive.ParabolicNilradicalLangHaar

/-! # A spherical moment for integration along the nilradical -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Topology Pointwise

namespace Langlands.RealReductive

open RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

namespace ParabolicPair
open XiLocalization

variable (P : ParabolicPair R) (d : R.IwasawaCoordinates)
local notation "N" => P.nilradicalSubgroup
local notation "L" => P.leviSlice
local notation "M" => P.zeroLeviSubgroup
local notation "J" => P.zeroLevi.maximalCompact
local notation "dj" => HarishChandraSchwartz.normalizedHaar J

private local instance : LocallyCompactSpace N :=
  P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
private local instance : SecondCountableTopology N :=
  P.nilradicalExpHomeomorph.symm.secondCountableTopology
private local instance : LocallyCompactSpace L := by
  let := R.locallyCompactSpace_zeroGroup
  exact P.isClosed_leviSlice.locallyCompactSpace
private local instance : SecondCountableTopology L := by
  let := R.secondCountableTopology_zeroGroup
  exact TopologicalSpace.Subtype.secondCountableTopology (P.leviSlice : Set R.zeroGroup)

def sliceM : L →* M := P.zeroLeviPart.comp P.leviSliceToLevi

def sliceRho (z : L) : ℝ := P.rho (P.splitCoord (P.leviSliceToLevi z))

theorem continuous_sliceM : Continuous P.sliceM :=
  P.continuous_zeroLeviPart.comp P.continuous_leviSliceToLevi

theorem continuous_sliceRho : Continuous P.sliceRho :=
  P.rho.continuous_of_finiteDimensional.comp (P.continuous_splitCoord.comp P.continuous_leviSliceToLevi)

theorem sliceRho_mul (a b : L) : P.sliceRho (a * b) = P.sliceRho a + P.sliceRho b := by
  simp only [sliceRho, map_mul, P.splitCoord_mul, map_add]

private theorem compact_mem (j : J) : ((j : M) : G) ∈ R.maximalCompact := by
  change (j : M) ∈ R.maximalCompact.subgroupOf P.zeroLeviSubgroup
  exact (congrArg (fun S : Subgroup M => (j : M) ∈ S) P.zeroLevi_maximalCompact).mp j.property

variable [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup] (μN : Measure P.nilradicalSubgroup) [IsHaarMeasure μN]

/-- The nonnegative normalized fibre integral in the order `z n`. -/
def xiFiber (t : ℝ) (z : L) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (P.sliceRho z)) *
    ∫⁻ n : N, ENNReal.ofReal (weight d t ((z.1 : G) * n)) ∂μN

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

theorem measurable_xiFiber (t : ℝ) : Measurable (P.xiFiber d μN t) := by
  have h : Continuous (fun p : L × N => weight d t ((p.1.1 : G) * p.2)) :=
    (weight_cont d t).comp ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))
  exact P.continuous_sliceRho.rexp.measurable.ennreal_ofReal.mul
    h.measurable.ennreal_ofReal.lintegral_prod_right'


set_option maxHeartbeats 800000 in
theorem finite_xiFiber_moment (μL : Measure L) [IsHaarMeasure μL] :
    ∃ (dM : P.zeroLevi.IwasawaCoordinates) (t : ℝ), 0 ≤ t ∧
      (∫⁻ z, P.xiFiber d μN t z * ENNReal.ofReal (sphericalXi dM (P.sliceM z)) ∂μL) ≠ ⊤ := by
  let := R.t2Space
  let := R.secondCountableTopology
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace_zeroGroup
  let := P.zeroLevi.secondCountableTopology
  let μ : Measure R.zeroGroup := haar
  obtain ⟨dM,D,hD⟩ := parabolicSphericalInduction A G R P
  obtain ⟨t,ht,hi⟩ := finite_ambient d D μ
  refine ⟨dM,t,ht,?_⟩
  let j := fun k : J => ((k : M) : G)
  have hj : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  rw [← average d t D μ dj j hj P.compact_mem] at hi
  let f (x : R.zeroGroup) := ENNReal.ofReal (weight d t x * ∫ k, D.iwasawaWeight (j k * x) ∂dj)
  have hf : Measurable f := by
    have hc : Continuous (fun x : R.zeroGroup => ∫ k, D.iwasawaWeight (j k * x) ∂dj) := by
      have hc' : Continuous (fun p : R.zeroGroup × J => D.iwasawaWeight (j p.2 * p.1)) :=
        D.continuous_iwasawaWeight.comp ((hj.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst))
      simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous hc' isCompact_univ (μ := dj)
    exact (((weight_cont d t).comp continuous_subtype_val).mul hc).measurable.ennreal_ofReal
  change (∫⁻ x, f x ∂μ) ≠ ⊤ at hi
  obtain ⟨c,hc,hμ,-⟩ := P.exists_pos_eq_smul_map_inducingSliceCompactMul μ μL μN
  rw [hμ, lintegral_smul_measure, lintegral_map hf P.continuous_inducingSliceCompactMul.measurable,
    lintegral_prod (fun p => f (P.inducingSliceCompactMul p)) (hf.comp P.continuous_inducingSliceCompactMul.measurable).aemeasurable] at hi
  let g (z : L) (n : N) := ENNReal.ofReal (weight d t ((z.1 : G) * n) *
    (Real.exp (P.sliceRho z) * sphericalXi dM (P.sliceM z)))
  have he (p : L × N) (k : R.maximalCompact) :
      f (P.inducingSliceCompactMul (p,k)) = g p.1 p.2 := by
    dsimp only [f, g, coe_inducingSliceCompactMul]
    rw [weight_right]
    have he' := hD (P.sliceM p.1) (P.splitCoord (P.leviSliceToLevi p.1)) p.2 k
    rw [← P.coe_splitPartExp, show (P.sliceM p.1 : G) * (P.splitPartExp
      (P.splitCoord (P.leviSliceToLevi p.1)) : G) = (p.1.1 : G) from
        P.zeroLeviPart_mul_splitPartExp _] at he'
    exact congrArg (fun r => ENNReal.ofReal (weight d t ((p.1.1 : G) * p.2) * r)) he'
  have hg : Measurable (Function.uncurry g) := by
    have heq : Function.uncurry g = f ∘ P.inducingSliceCompactMul ∘ (fun p => (p,1)) := funext fun p => (he p 1).symm
    rw [heq]
    exact
      (hf.comp (P.continuous_inducingSliceCompactMul.comp
      (continuous_id.prodMk (continuous_const (y := (1 : R.maximalCompact))))).measurable)
  have hg' : (∫⁻ p, Function.uncurry g p ∂μL.prod μN) ≠ ⊤ := by
    intro h
    apply hi
    simp_rw [he]
    simpa only [lintegral_const, measure_univ, mul_one, Function.uncurry, h, ENNReal.smul_def,
      smul_eq_mul, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hc.ne')] using
      congrArg (fun a : ℝ≥0∞ => c • a) h
  rw [lintegral_prod _ hg.aemeasurable] at hg'
  convert hg' using 2
  funext z
  dsimp only [xiFiber, Function.uncurry, g]
  simp_rw [ENNReal.ofReal_mul (weight_pos d t _).le, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  ring

section
omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

open private nilradicalLeviConjEquiv from Langlands.Representation.RealReductive.ParabolicNilradicalLangHaar

private def compactInLevi (k : J) : P.leviSubgroup := ⟨k.1, k.1.property.1⟩

private theorem compact_conj_map (k : J) :
    μN.map (nilradicalLeviConjEquiv P (P.compactInLevi k)) = μN := by
  let := R.t2Space
  let e := nilradicalLeviConjEquiv P (P.compactInLevi k)
  let T (p : J × N) := P.nilradicalLeviConj (P.compactInLevi p.1) p.2
  have ht : Continuous T := by
    have hj : Continuous (fun p : J × N => ((p.1 : M) : G)) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    exact ((hj.mul (continuous_subtype_val.comp continuous_snd)).mul hj.inv).subtype_mk _
  obtain ⟨U,hu,hc⟩ := exists_compact_mem_nhds (1 : N)
  let S := T '' (univ ×ˢ U)
  have hS : IsCompact S := (isCompact_univ.prod hu).image ht
  have hs : S ∈ 𝓝 (1 : N) := mem_of_superset hc fun n hn =>
    ⟨(1,n), ⟨mem_univ _,hn⟩, Subtype.ext (show (1 : G) * n * 1⁻¹ = (n : G) by simp)⟩
  have he : e ⁻¹' S = S := by
    ext n
    constructor
    · rintro ⟨⟨j,a⟩,⟨-,ha⟩,h⟩
      refine ⟨(k⁻¹ * j,a),⟨mem_univ _,ha⟩,e.injective ?_⟩
      rw [← h]
      apply Subtype.ext
      change ((k : M) : G) * ((((k : M) : G)⁻¹ * (j : M)) * (a : G) *
        (((k : M) : G)⁻¹ * (j : M))⁻¹) * ((k : M) : G)⁻¹ = ((j : M) : G) * a * ((j : M) : G)⁻¹
      group
    · rintro ⟨⟨j,a⟩,⟨-,ha⟩,rfl⟩
      refine ⟨(k * j,a),⟨mem_univ _,ha⟩,Subtype.ext ?_⟩
      change (((k : M) : G) * (j : M)) * (a : G) * (((k : M) : G) * (j : M))⁻¹ =
        ((k : M) : G) * (((j : M) : G) * a * ((j : M) : G)⁻¹) * ((k : M) : G)⁻¹
      group
  have : IsHaarMeasure (μN.map e) := e.isHaarMeasure_map μN
  have h := isMulLeftInvariant_eq_smul (μN.map e) μN
  have hm := congrArg (fun ν : Measure N => ν S) h
  simp only [map_apply (show Measurable e from e.continuous.measurable) hS.measurableSet, he, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul] at hm
  have h1 : haarScalarFactor (μN.map e) μN = 1 := by
    apply ENNReal.coe_eq_one.mp
    have heq := congrArg (· * (μN S)⁻¹) hm.symm
    simpa only [mul_assoc, ENNReal.mul_inv_cancel (measure_pos_of_mem_nhds μN hs).ne' hS.measure_lt_top.ne, mul_one] using heq
  rw [h, h1, one_smul]

private theorem xiFiber_compact (t : ℝ) (k : J) :
    ∃ b : L, P.sliceM b = k ∧ ∀ x, P.xiFiber d μN t (x * b) = P.xiFiber d μN t x := by
  let b := P.leviSliceCoordinates (k,1)
  have hb : (b.1 : G) = ((k : M) : G) := by
    change ((k : M) : G) * (P.splitPartExp 0 : G) = _
    rw [P.splitPartExp_zero, Subgroup.coe_one, mul_one]
  have hb' : (P.leviSliceToLevi b : G) ∈ M := hb.symm ▸ (k : M).property
  refine ⟨b, congrArg Prod.fst (P.leviSliceCoordinates.symm_apply_apply (k,1)), fun x => ?_⟩
  have hr : P.sliceRho b = 0 := by rw [sliceRho,P.splitCoord_of_mem hb',map_zero]
  rw [xiFiber, P.sliceRho_mul, hr, add_zero, xiFiber]
  congr 1
  let e := nilradicalLeviConjEquiv P (P.compactInLevi k)
  let f (n : N) := ENNReal.ofReal (weight d t ((x.1 : G) * n))
  have hf : Measurable f := ((weight_cont d t).comp (continuous_const.mul continuous_subtype_val)).measurable.ennreal_ofReal
  change _ = ∫⁻ n, f n ∂μN
  have h := lintegral_map hf (show Measurable e from e.continuous.measurable) (μ := μN)
  rw [show μN.map e = μN from P.compact_conj_map μN k] at h
  rw [h]
  apply lintegral_congr
  intro n
  have he : ((x * b).1 : G) * n = (x.1 : G) * e n * ((k : M) : G) := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hb]
    change _ = (x.1 : G) * (((k : M) : G) * n * ((k : M) : G)⁻¹) * _
    group
  rw [he, weight_right d t _ (⟨_,P.compact_mem k⟩ : R.maximalCompact)]

omit [BorelSpace P.nilradicalSubgroup] [IsHaarMeasure μN] in
private theorem xiFiber_compare (t : ℝ) (ht : 0 ≤ t) (S : Set L) (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ S, ∀ x, P.xiFiber d μN t x ≤ ENNReal.ofReal C * P.xiFiber d μN t (b * x) := by
  obtain ⟨C,hC,h⟩ := weight_compare d t ht (hS.image (show Continuous (fun z : L => (z.1 : G))
    from continuous_subtype_val.comp continuous_subtype_val))
  obtain ⟨B,hB⟩ := (hS.image P.continuous_sliceRho.neg).bddAbove
  refine ⟨Real.exp B * C, mul_pos (Real.exp_pos _) hC, fun b hb x => ?_⟩
  have he : Real.exp (P.sliceRho x) ≤ Real.exp B * Real.exp (P.sliceRho (b * x)) := by
    have hb' : -P.sliceRho b ≤ B := hB (mem_image_of_mem _ hb)
    rw [← Real.exp_add, Real.exp_le_exp, P.sliceRho_mul]
    linarith
  simp only [xiFiber, ENNReal.ofReal_mul (Real.exp_nonneg B)]
  rw [mul_mul_mul_comm (ENNReal.ofReal (Real.exp B)), ← ENNReal.ofReal_mul (Real.exp_nonneg B)]
  apply mul_le_mul' (ENNReal.ofReal_le_ofReal he)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro n
  dsimp only
  rw [← ENNReal.ofReal_mul hC.le, Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc]
  exact ENNReal.ofReal_le_ofReal (h _ (mem_image_of_mem _ hb) _)

end
omit [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup] in
private theorem exists_slice_measure : ∃ ν : Measure L, IsHaarMeasure ν ∧ IsMulRightInvariant ν := by
  let := R.t2Space
  let := P.zeroLevi.locallyCompactSpace
  let := P.zeroLevi.secondCountableTopology
  let := P.locallyCompactSpace_splitPartSlice
  let := P.secondCountableTopology_splitPartSlice
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace P.splitPartSlice := borel _
  let : BorelSpace P.splitPartSlice := ⟨rfl⟩
  let μ : Measure M := haar
  let ν : Measure P.splitPartSlice := haar
  let : IsMulRightInvariant μ := P.zeroLevi.isMulRightInvariant_haar μ
  let : IsMulRightInvariant ν := ⟨fun g => by
    rw [show (· * g) = (g * ·) from funext (fun x => mul_comm x g), map_mul_left_eq_self]⟩
  let e := P.leviSliceCoordinates
  have he : Measurable e := e.continuous.measurable
  refine ⟨(μ.prod ν).map e, e.isHaarMeasure_map _, ⟨fun x => ?_⟩⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [map_map (measurable_mul_const _) he,
    show (· * e y) ∘ e = e ∘ (· * y) from funext fun a => (map_mul e a y).symm,
    ← map_map he (measurable_mul_const _), map_mul_right_eq_self]

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] in
/-- The normalized nilradical integral for some decay power is bounded by the
spherical function of the zero Levi in compatible coordinates. -/
theorem exists_xiFiber_le : ∃ (dM : P.zeroLevi.IwasawaCoordinates) (t C : ℝ),
    0 ≤ t ∧ 0 ≤ C ∧ ∀ x, P.xiFiber d μN t x ≤ ENNReal.ofReal (C * sphericalXi dM (P.sliceM x)) := by
  let := R.t2Space
  let : MeasurableSpace R.zeroGroup := borel _
  let : BorelSpace R.zeroGroup := ⟨rfl⟩
  obtain ⟨ν,hν,hν'⟩ := P.exists_slice_measure
  obtain ⟨dM,t,ht,h⟩ := P.finite_xiFiber_moment d μN ν
  obtain ⟨C,hC,hC'⟩ := spherical ν dM P.sliceM P.continuous_sliceM (P.xiFiber d μN t)
    (P.measurable_xiFiber d μN t) (P.xiFiber_compact d μN t) (P.xiFiber_compare d μN t ht) h
  exact ⟨dM,t,C,ht,hC,hC'⟩

end ParabolicPair
end Langlands.RealReductive
