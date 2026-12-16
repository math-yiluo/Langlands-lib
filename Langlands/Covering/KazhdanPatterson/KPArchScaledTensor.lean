import Langlands.Covering.KazhdanPatterson.KPArchComplexSmoothing

/-! # Descent of scaled convolution powers from a finite product -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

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

/-- The family on the quotient pulls back to the pointwise tensor of the local families. -/
def IsPowerTensor (f : ∀ i, ℕ → G i → ℂ) (F : ℕ → H → ℂ) : Prop :=
  ∀ j x, F j (q x) = ∏ i, f i j (x i)

/-- The extra quotient scale is independent of the chosen tensor. -/
theorem exists_scaled_tensor (hp : IsProperMap q) (hs : Function.Surjective q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (f : ∀ i, ℕ → G i → ℂ) (F : ℕ → H → ℂ) (a : ι → ℝ),
      (∀ i, IsScaledPowerFamily (μ i) (f i) (a i)) → IsPowerTensor q f F →
      IsScaledPowerFamily m F (c * ∏ i, a i) := by
  let ν := (Measure.pi μ).map q
  have hν : ν.IsHaarMeasure := isHaarMeasure_map _ q hp.continuous hs
    (isProperMap_iff_tendsto_cocompact.mp hp).2
  let c := haarScalarFactor m ν
  have hc : 0 < c := haarScalarFactor_pos_of_isHaarMeasure m ν
  refine ⟨c, hc, ?_⟩
  intro f F a hf hF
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
  refine ⟨mul_pos hc ha, hcont 0, hcomp, ?_, ?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    rw [← map_inv, hF, hF, map_prod]
    exact Finset.prod_congr rfl fun i _ => (hf i).2.2.2.1 (x i)
  · have hstep (j : ℕ) (x : ∀ i, G i) : convolutionIntegral m (F 0) (F j) (q x) =
        ((c : ℝ) * ∏ i, a i : ℝ) * F (j+1) (q x) := by
      let I : H → ℂ := fun y => F 0 y * F j (y⁻¹ * q x)
      have hi : Continuous I := (hcont 0).mul ((hcont j).comp (continuous_inv.mul continuous_const))
      have he : (∫ y, I y ∂m) = (c : ℂ) * ∫ z, I (q z) ∂Measure.pi μ := by
        have hm : m = c • (Measure.pi μ).map q := isMulLeftInvariant_eq_smul m ν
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

end Langlands.KazhdanPatterson.KPArchRadial
