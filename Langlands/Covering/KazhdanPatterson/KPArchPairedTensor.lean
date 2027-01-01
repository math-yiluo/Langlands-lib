import Langlands.Covering.KazhdanPatterson.KPArchScaledTensor

/-! # Comparing convolution scales for two tensors on the same product -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.Hecke Langlands.TraceFormula
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical NNReal

variable {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  (q : (∀ i, G i) →* H) (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
  (m : Measure H) [IsHaarMeasure m]

private theorem tensor_of_map (hp : IsProperMap q) (hs : Function.Surjective q)
    (c : ℝ≥0) (hc : 0 < c) (hm : m = c • (Measure.pi μ).map q)
    (f : ∀ i, ℕ → G i → ℂ) (F : ℕ → H → ℂ) (a : ι → ℝ)
    (hf : ∀ i, IsScaledPowerFamily (μ i) (f i) (a i)) (hF : IsPowerTensor q f F) :
    IsScaledPowerFamily m F ((c : ℝ) * ∏ i, a i) := by
  have ha : 0 < ∏ i, a i := Finset.prod_pos fun i _ => (hf i).1
  have hcont (j : ℕ) : Continuous (F j) := by
    apply (hp.isClosedMap.isQuotientMap hp.continuous hs).continuous_iff.mpr
    simp only [Function.comp_def, hF j]
    refine continuous_finsetProd _ fun i _ => Continuous.comp ?_ (continuous_apply i)
    obtain ⟨hi,hc',hs',_,he⟩ := hf i
    have hne : (a i : ℂ)^j ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hi.ne')
    have h := (positiveConvolutionPower_continuous_hasCompactSupport (μ i) hc' hs' j).1
    rw [he] at h
    simpa only [inv_smul_smul₀ hne] using (h.const_smul ((a i : ℂ)^j)⁻¹)
  have hcomp : HasCompactSupport (F 0) := by
    apply HasCompactSupport.intro ((isCompact_univ_pi (s := fun i => tsupport (f i 0))
      (fun i => (hf i).2.2.1.isCompact)).image hp.continuous)
    intro y hy
    obtain ⟨x,rfl⟩ := hs y
    rw [hF]
    by_contra hn
    exact hy ⟨x,fun i _ => subset_tsupport _ (fun h => hn (Finset.prod_eq_zero (Finset.mem_univ i) h)),rfl⟩
  refine ⟨mul_pos (NNReal.coe_pos.mpr hc) ha, hcont 0, hcomp, ?_, ?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    rw [← map_inv, hF, hF, map_prod]
    exact Finset.prod_congr rfl fun i _ => (hf i).2.2.2.1 (x i)
  · have hstep (j : ℕ) (x : ∀ i, G i) : convolutionIntegral m (F 0) (F j) (q x) =
        ((c : ℝ) * ∏ i, a i : ℝ) * F (j+1) (q x) := by
      let I : H → ℂ := fun y => F 0 y * F j (y⁻¹ * q x)
      have hi : Continuous I := (hcont 0).mul ((hcont j).comp (continuous_inv.mul continuous_const))
      have he : (∫ y, I y ∂m) = (c : ℂ) * ∫ z, I (q z) ∂Measure.pi μ := by
        rw [hm, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
          integral_map hp.continuous.measurable.aemeasurable hi.aestronglyMeasurable]
      change (∫ y, I y ∂m) = _
      rw [he, hF, Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      have hi' (z : ∀ i, G i) : I (q z) = ∏ i, f i 0 (z i) * f i j ((z i)⁻¹ * x i) := by
        simp only [I, ← map_inv, ← map_mul, hF 0, hF j, Pi.mul_apply, Pi.inv_apply,
          Finset.prod_mul_distrib]
      simp_rw [hi']
      rw [integral_fintype_prod_eq_prod (fun i y => f i 0 y * f i j (y⁻¹ * x i))]
      apply Finset.prod_congr rfl
      intro i _
      simpa only [zero_add, convolutionIntegral] using (hf i).convolution 0 j (x i)
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [positiveConvolutionPower_succ m (hcont 0) hcomp, ih]
      funext y
      obtain ⟨x,rfl⟩ := hs y
      rw [Pi.smul_apply, smul_eq_mul, pow_succ, mul_assoc, ← hstep]
      rw [convolutionIntegral, convolutionIntegral, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- If the first tensor descends and the second stays on the product, the
quotient volume accounts for the change in their convolution scales. -/
def PairedTensorStatement {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  (q : (∀ i, G i) →* H) (μ : ∀ i, Measure (G i))
    [∀ i, (μ i).IsHaarMeasure] (m : Measure H) [IsHaarMeasure m] : Prop :=
  IsProperMap q → Function.Surjective q →
  ∀ (f g : ∀ i, ℕ → G i → ℂ) (F : ℕ → H → ℂ) (a c : ι → ℝ),
  (∀ i, IsScaledPowerFamily (μ i) (f i) (a i)) →
  (∀ i, IsScaledPowerFamily (μ i) (g i) (c i * a i)) → IsPowerTensor q f F →
  ∃ x y : ℝ, IsScaledPowerFamily m F x ∧
    IsScaledPowerFamily (Measure.pi μ) (fun j z => ∏ i, g i j (z i)) y ∧
    ∀ U : Set H, MeasurableSet U → m.real U * y = (Measure.pi μ).real (q ⁻¹' U) * (∏ i, c i) * x

theorem pairedTensor : PairedTensorStatement q μ m := by
  intro hp hs f g F a c hf hg hF
  let ν := (Measure.pi μ).map q
  have hν : ν.IsHaarMeasure := isHaarMeasure_map _ q hp.continuous hs
    (isProperMap_iff_tendsto_cocompact.mp hp).2
  let d := haarScalarFactor m ν
  have hd : 0 < d := haarScalarFactor_pos_of_isHaarMeasure m ν
  have hm : m = d • (Measure.pi μ).map q := isMulLeftInvariant_eq_smul m ν
  have hi : Measure.pi μ = (1 : ℝ≥0) • (Measure.pi μ).map (MonoidHom.id (∀ i, G i)) := by
    rw [one_smul]
    exact Measure.map_id.symm
  refine ⟨_, _, tensor_of_map q μ m hp hs d hd hm f F a hf hF,
    tensor_of_map (MonoidHom.id (∀ i, G i)) μ (Measure.pi μ) isProperMap_id Function.surjective_id
      1 one_pos hi g _ (fun i => c i * a i) hg (fun _ _ => rfl), ?_⟩
  intro U hU
  rw [measureReal_def, hm, Measure.smul_apply, Measure.map_apply hp.continuous.measurable hU,
    ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_one,
    one_mul, Finset.prod_mul_distrib, measureReal_def]
  ac_rfl

end Langlands.KazhdanPatterson.KPArchRadial
