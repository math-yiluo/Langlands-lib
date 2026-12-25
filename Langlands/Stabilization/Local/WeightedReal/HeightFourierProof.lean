import Langlands.Stabilization.Local.WeightedReal.HeightFourier

/-! # Fourier pairing, translation and inversion under a projected cutoff -/

noncomputable section

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace ComplexConjugate

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
  {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]

theorem heightCoefficient_eq_fourier (J : A → ℂ) : heightCoefficient J = 𝓕 J := rfl

theorem heightHat_eq_fourierInv (b : A → ℂ) : heightHat b = 𝓕⁻ b := by
  funext t
  rw [Real.fourierInv_eq]
  rfl

theorem heightHat_neg (b : A → ℂ) (t : A) : heightHat b (-t) = 𝓕 b t := by
  rw [heightHat_eq_fourierInv, Real.fourierInv_eq_fourier_neg, neg_neg]

theorem heightCoefficient_add (J : A → ℂ) (u X : A) :
    heightCoefficient (fun t => J (t + u)) X =
      (𝐞 ⟪u, X⟫ : ℂ) * heightCoefficient J X :=
  congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ A) J u) X

theorem continuous_heightCoefficient {J : A → ℂ} (hJ : Integrable J) :
    Continuous (heightCoefficient J) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ A)
    Real.continuous_fourierChar (continuous_fst.inner continuous_snd) hJ

theorem integrable_heightCharacter {J : A → ℂ} (hJ : Integrable J) (X : A) :
    Integrable (fun t => (𝐞 (-⟪t, X⟫) : ℂ) * J t) :=
  (Real.fourierIntegral_convergent_iff X).2 hJ

theorem heightHat_conj_neg (b : A → ℂ) (t : A) :
    heightHat (fun X => conj (b X)) (-t) = conj (heightHat b t) := by
  unfold heightHat
  rw [← integral_conj]
  apply integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp [Real.fourierChar_apply, ← Complex.exp_conj, map_ofNat]

private theorem pairing {J b : A → ℂ} (hJ : Integrable J) (hb : Integrable b) :
    Integrable (fun X => heightCoefficient J X * b X) ∧
    Integrable (fun t => J t * heightHat b (-t)) ∧
    heightPairing J b = (∫ t, J t * heightHat b (-t)) := by
  simp_rw [heightHat_neg]
  refine ⟨hb.bdd_mul (continuous_heightCoefficient hJ).aestronglyMeasurable
    (Filter.Eventually.of_forall (Real.norm_fourier_le_integral_norm J)),
    hJ.mul_bdd (continuous_heightCoefficient hb).aestronglyMeasurable
      (Filter.Eventually.of_forall (Real.norm_fourier_le_integral_norm b)), ?_⟩
  have hflip : (innerₗ A).flip = innerₗ A := by
    ext x y
    exact real_inner_comm _ _
  have hp := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ A)
    Real.continuous_fourierChar (continuous_fst.inner continuous_snd) hJ hb
  rw [hflip] at hp
  exact hp

theorem heightFourier (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] :
    HeightFourierStatement A := by
  intro J b hJ hb
  obtain ⟨ha, ht, he⟩ := pairing hJ hb
  refine ⟨integrable_heightCharacter hJ, continuous_heightCoefficient hJ,
    heightCoefficient_add J, ha, ht, he, heightHat_conj_neg b, ?_⟩
  have hc : Integrable (fun X => conj (b X)) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hb
  simpa only [heightHat_conj_neg] using pairing hJ hc

section Projection

variable (i : B →L[ℝ] A) {J : A → ℂ} {b : B → ℂ}

private theorem integrable_shift_product (hJ : Continuous J) (h₁ : Integrable J)
    {g : B → ℂ} (hg : Continuous g) (h₂ : Integrable g) :
    Integrable (fun z : A × B => J (z.1 + i z.2) * g z.2) (volume.prod volume) := by
  have hc : Continuous (fun z : A × B => J (z.1 + i z.2) * g z.2) :=
    (hJ.comp (continuous_fst.add (i.continuous.comp continuous_snd))).mul
      (hg.comp continuous_snd)
  refine (integrable_prod_iff' hc.aestronglyMeasurable).2
    ⟨Filter.Eventually.of_forall fun t => (h₁.comp_add_right (i t)).mul_const (g t), ?_⟩
  simp only [norm_mul, integral_mul_const, integral_add_right_eq_self (fun u => ‖J u‖)]
  exact h₂.norm.const_mul _

private theorem coefficient_of_shift_integral (p : A →L[ℝ] B)
    (hp : ∀ X t, ⟪i t, X⟫ = ⟪t, p X⟫)
    {g : B → ℂ} (h : Integrable (fun z : A × B => J (z.1 + i z.2) * g z.2)
      (volume.prod volume)) (X : A) :
    heightCoefficient (fun u => ∫ t, J (u + i t) * g t) X =
      heightCoefficient J X * heightHat g (p X) := by
  let χ := fun u : A => (𝐞 (-⟪u, X⟫) : ℂ)
  have hc : Continuous χ := by
    exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const).neg)
  have h' : Integrable (Function.uncurry (fun u t => χ u * (J (u + i t) * g t)))
      (volume.prod volume) := by
    refine h.bdd_mul (hc.comp continuous_fst).aestronglyMeasurable (c := 1) ?_
    exact Filter.Eventually.of_forall fun z => le_of_eq (Circle.norm_coe _)
  change (∫ u, χ u * ∫ t, J (u + i t) * g t) = _
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap h']
  conv_rhs => rw [heightHat, ← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp_rw [← mul_assoc, integral_mul_const]
  change heightCoefficient (fun u => J (u + i t)) X * g t = _
  rw [heightCoefficient_add, hp, mul_comm (heightCoefficient J X)]

omit [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] in
private theorem continuous_cutoff_of_bound {g : B → ℂ} (hg : Integrable g)
    (hJ : Continuous J) {C : ℝ} (hC : ∀ u, ‖J u‖ ≤ C) :
    Continuous (fun u => ∫ t, J (u + i t) * g t) := by
  apply continuous_of_dominated (bound := fun t => C * ‖g t‖)
  · intro u
    exact (hJ.comp (continuous_const.add i.continuous)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · intro u
    exact Filter.Eventually.of_forall fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · exact hg.norm.const_mul _
  · exact Filter.Eventually.of_forall fun t =>
      (hJ.comp (continuous_id.add continuous_const)).mul continuous_const

theorem heightHat_coefficient {J : A → ℂ} (hc : Continuous J) (h₁ : Integrable J)
    (h₂ : Integrable (heightCoefficient J)) (u : A) :
    heightHat (heightCoefficient J) u = J u := by
  rw [heightHat_eq_fourierInv, heightCoefficient_eq_fourier]
  exact h₁.fourierInv_fourier_eq h₂ hc.continuousAt

theorem projectedFourier (p : A →L[ℝ] B) : ProjectedFourierStatement A B p i := by
  intro hp J b hJ h₁ hb h₂ hg
  let g := fun t => heightHat b (-t)
  have he : g = 𝓕 b := funext (heightHat_neg b)
  have cg : Continuous g := he.symm ▸ (show Continuous (𝓕 b) from continuous_heightCoefficient h₂)
  have hprod := integrable_shift_product i hJ h₁ cg hg
  have hS : Integrable (spectralCutoff i J b) := hprod.integral_prod_left
  have hcoeff (X : A) : heightCoefficient (spectralCutoff i J b) X =
      heightCoefficient J X * b (p X) := by
    change heightCoefficient (fun u => ∫ t, J (u + i t) * g t) X = _
    rw [coefficient_of_shift_integral i p hp hprod X]
    have hgb : heightHat g (p X) = b (p X) := by
      rw [he, heightHat_eq_fourierInv]
      exact h₂.fourierInv_fourier_eq (he ▸ (show Integrable g from hg)) hb.continuousAt
    rw [hgb]
  refine ⟨hS, hcoeff, fun hJ' => ?_⟩
  have hbound (u : A) : ‖J u‖ ≤ ∫ X, ‖heightCoefficient J X‖ := by
    conv_lhs => rw [← heightHat_coefficient hJ h₁ hJ' u, heightHat_eq_fourierInv,
      Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  have hcont : Continuous (spectralCutoff i J b) := continuous_cutoff_of_bound i hg hJ hbound
  have hbnd (X : A) : ‖b (p X)‖ ≤ ∫ t, ‖g t‖ := by
    have hgb : 𝓕⁻ g (p X) = b (p X) := by
      rw [he]
      exact h₂.fourierInv_fourier_eq (he ▸ (show Integrable g from hg)) hb.continuousAt
    rw [← hgb, Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  have hψ := hJ'.mul_bdd (hb.comp p.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall hbnd)
  refine ⟨hψ, fun u => ?_⟩
  have hs' : Integrable (heightCoefficient (spectralCutoff i J b)) := by
    rw [funext hcoeff]
    exact hψ
  rw [← funext hcoeff]
  exact (heightHat_coefficient hcont hS hs' u).symm

end Projection

theorem heightInversion (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] :
    HeightInversionStatement A B := ⟨heightFourier A, fun p i => projectedFourier i p⟩

end Langlands.Stabilization.Local.WeightedReal
