import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Linear changes of variables measured by a parallelepiped, and orthant integrals

For a linear isomorphism `A : ℝ^ι ≃ ℝ^n`, Lebesgue measure on `ℝ^n` is the image under `A` of
`vol(P) ·` Lebesgue measure on `ℝ^ι`, where `P` is the parallelepiped spanned by the images of the
coordinate vectors. The module states this as a formula for integrals
(`integrable_and_integral_comp_linearEquiv_symm`) and applies it to functions that, in the
coordinates of `A`, are a product of exponentials on half-lines and a function of the remaining
coordinates (`integrable_and_integral_orthant_exp_comp_symm`).

This is the computation of the integral over the split component `𝔞_Q = 𝔞_Q^G ⊕ 𝔞_G` behind
the factor displayed in Lapid 2011, §7 (p.324): the half-lines are the coroot coordinates on
`𝔞_Q^G`, each contributing one minus sign, and the volume of the parallelepiped is
`vol(𝔞_Q^G / L_Q)` (Arthur 1980, p.115). Lapid's display evaluates the signed summands
`(−1)^{dim 𝔞_Q^G} I_Q` and shows the factor without the sign. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Analysis

/-- **Fubini for a product of one-variable functions and a function of the other variables.**
On `ℝ^{ι₁ ⊕ ι₂}`, the function `s ↦ ∏_α h₁_α(s_α) · h₂(s|_{ι₂})` is integrable when the `h₁_α`
and `h₂` are, and its integral is `∏_α ∫ h₁_α · ∫ h₂`. -/
theorem integrable_and_integral_sum_pi_prod {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {h₁ : ι₁ → ℝ → ℂ} {h₂ : (ι₂ → ℝ) → ℂ} (hi₁ : ∀ α, Integrable (h₁ α))
    (hi₂ : Integrable h₂) :
    Integrable (fun s : (ι₁ ⊕ ι₂) → ℝ =>
        (∏ α, h₁ α (s (Sum.inl α))) * h₂ (fun r => s (Sum.inr r))) ∧
      ∫ s : (ι₁ ⊕ ι₂) → ℝ, (∏ α, h₁ α (s (Sum.inl α))) * h₂ (fun r => s (Sum.inr r)) =
        (∏ α, ∫ t, h₁ α t) * ∫ y, h₂ y := by
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ => ℝ)
  have hE : MeasurePreserving E volume volume := volume_measurePreserving_sumPiEquivProdPi _
  let g : (ι₁ → ℝ) × (ι₂ → ℝ) → ℂ := fun p => (∏ α, h₁ α (p.1 α)) * h₂ p.2
  have hprod : Integrable (fun t : ι₁ → ℝ => ∏ α, h₁ α (t α)) := Integrable.fintype_prod hi₁
  have hg : Integrable g (volume : Measure ((ι₁ → ℝ) × (ι₂ → ℝ))) := hprod.mul_prod hi₂
  refine ⟨(hE.integrable_comp_emb E.measurableEmbedding).mpr hg, ?_⟩
  have h1 : ∫ s : (ι₁ ⊕ ι₂) → ℝ, (∏ α, h₁ α (s (Sum.inl α))) * h₂ (fun r => s (Sum.inr r)) =
      ∫ p, g p := hE.integral_comp' (f := E) g
  rw [h1]
  refine (integral_prod_mul (μ := (volume : Measure (ι₁ → ℝ))) (ν := (volume : Measure (ι₂ → ℝ)))
    (fun t : ι₁ → ℝ => ∏ α, h₁ α (t α)) h₂).trans ?_
  rw [integral_fintype_prod_volume_eq_prod]

/-- **Change of variables for a linear isomorphism, with the volume of a parallelepiped.** Let
`A : ℝ^ι ≃ ℝ^n` be a linear isomorphism and `g` integrable on `ℝ^ι`. Then `Y ↦ g(A⁻¹ Y)` is
integrable on `ℝ^n` and `∫ g(A⁻¹ Y) dY = vol(P) ∫ g`, where `P` is the parallelepiped spanned by
the vectors `A(e_b)`. Proof: the image of Lebesgue measure under `A⁻¹` is a Haar measure on
`ℝ^ι`, hence a multiple of Lebesgue measure; the multiple is read off on the unit cube, whose
image under `A` is `P`. -/
theorem integrable_and_integral_comp_linearEquiv_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (A : (ι → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) {g : (ι → ℝ) → ℂ} (hg : Integrable g) :
    Integrable (fun Y : Fin n → ℝ => g (A.symm Y)) ∧
      ∫ Y : Fin n → ℝ, g (A.symm Y) =
        ((volume (parallelepiped fun b : ι => A (Pi.single b (1 : ℝ)))).toReal : ℂ) *
          ∫ s, g s := by
  let Ac : (ι → ℝ) ≃L[ℝ] (Fin n → ℝ) := A.toContinuousLinearEquiv
  let e : (Fin n → ℝ) ≃ᵐ (ι → ℝ) := Ac.symm.toHomeomorph.toMeasurableEquiv
  have he : ∀ Y, e Y = A.symm Y := fun _ => rfl
  set μ' : Measure (ι → ℝ) := Measure.map e volume with hμ'def
  have hHaar : μ'.IsAddHaarMeasure :=
    ContinuousLinearEquiv.isAddHaarMeasure_map Ac.symm (volume : Measure (Fin n → ℝ))
  set k : ℝ≥0 := Measure.addHaarScalarFactor μ' volume with hk
  have hμ' : μ' = k • (volume : Measure (ι → ℝ)) :=
    Measure.isAddLeftInvariant_eq_smul μ' volume
  -- the constant, on the unit cube
  have hcube : volume (Icc (0 : ι → ℝ) 1) = 1 := by
    rw [Real.volume_Icc_pi]
    simp
  have himage : (parallelepiped fun b : ι => A (Pi.single b (1 : ℝ))) =
      e ⁻¹' Icc (0 : ι → ℝ) 1 := by
    have h1 : (fun b : ι => A (Pi.single b (1 : ℝ))) =
        (A : (ι → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ∘ fun b : ι => Pi.single b ((1 : ι → ℝ) b) := rfl
    rw [h1, ← image_parallelepiped, parallelepiped_single, uIcc_of_le zero_le_one]
    ext Y
    constructor
    · rintro ⟨s, hs, rfl⟩
      change A.symm (A s) ∈ Icc (0 : ι → ℝ) 1
      rwa [LinearEquiv.symm_apply_apply]
    · intro hY
      exact ⟨A.symm Y, hY, A.apply_symm_apply Y⟩
  have hvol : volume (parallelepiped fun b : ι => A (Pi.single b (1 : ℝ))) = (k : ℝ≥0∞) := by
    rw [himage, ← MeasurableEquiv.map_apply e, ← hμ'def, hμ', Measure.smul_apply, hcube,
      ENNReal.smul_def, smul_eq_mul, mul_one]
  have hint : Integrable g μ' := by
    rw [hμ']
    exact hg.smul_measure_nnreal
  refine ⟨(integrable_map_equiv e g).mp hint, ?_⟩
  have h1 : ∫ Y : Fin n → ℝ, g (A.symm Y) = ∫ s, g s ∂μ' :=
    (integral_map_equiv e g).symm
  rw [h1, hμ', integral_smul_nnreal_measure, hvol, ENNReal.coe_toReal, NNReal.smul_def,
    Complex.real_smul]

/-- The parallelepiped spanned by the images `A(e_b)` of the coordinate vectors under a linear
isomorphism `A : ℝ^ι ≃ ℝ^n` has positive volume: the `A(e_b)` form a basis of `ℝ^n`. -/
theorem volume_parallelepiped_linearEquiv_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (A : (ι → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    0 < (volume (parallelepiped fun b : ι => A (Pi.single b (1 : ℝ)))).toReal := by
  let bs := (Pi.basisFun ℝ ι).map A
  have hcoe : (bs.parallelepiped : Set (Fin n → ℝ)) =
      parallelepiped fun b : ι => A (Pi.single b (1 : ℝ)) := by
    rw [Module.Basis.coe_parallelepiped]
    congr 1
    funext b
    simp [bs]
  rw [← hcoe]
  exact ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior _ bs.parallelepiped.interior_nonempty).ne'
    bs.parallelepiped.isCompact.measure_lt_top.ne

/-- The exponential `t ↦ e^{zt}` on the half-line `t > a` is integrable for `Re z < 0`, with
integral `−e^{za}/z`. -/
theorem integrable_and_integral_indicator_Ioi_cexp {z : ℂ} (hz : z.re < 0) (a : ℝ) :
    Integrable ((Ioi a).indicator fun t : ℝ => Complex.exp (z * t)) ∧
      ∫ t : ℝ, (Ioi a).indicator (fun t : ℝ => Complex.exp (z * t)) t =
        -Complex.exp (z * a) / z :=
  ⟨(integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_complex_Ioi hz a), by
    rw [integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi hz a]⟩

/-- **Orthant integrals in linear coordinates.** Let `A : ℝ^{ι₁ ⊕ ι₂} ≃ ℝ^n` be a linear
isomorphism, `a_α ∈ ℝ` and `z_α ∈ ℂ` with `Re z_α < 0` for `α ∈ ι₁`, and `θ` integrable on
`ℝ^{ι₂}`. For `Y ∈ ℝ^n` with coordinates `s = A⁻¹ Y`, put
`Θ(Y) = ∏_α 1[s_α > a_α] e^{z_α s_α} · θ(s|_{ι₂})`. Then `Θ` is integrable and
`∫ Θ = vol(P) · ∏_α (−e^{z_α a_α}/z_α) · ∫ θ`, with `P` the parallelepiped spanned by the vectors
`A(e_b)`. -/
theorem integrable_and_integral_orthant_exp_comp_symm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {n : ℕ} (A : ((ι₁ ⊕ ι₂) → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (a : ι₁ → ℝ) {z : ι₁ → ℂ} (hz : ∀ α, (z α).re < 0) {θ : (ι₂ → ℝ) → ℂ} (hθ : Integrable θ) :
    Integrable (fun Y : Fin n → ℝ =>
        (∏ α, (Ioi (a α)).indicator (fun t : ℝ => Complex.exp (z α * t))
          (A.symm Y (Sum.inl α))) * θ (fun r => A.symm Y (Sum.inr r))) ∧
      ∫ Y : Fin n → ℝ, (∏ α, (Ioi (a α)).indicator (fun t : ℝ => Complex.exp (z α * t))
          (A.symm Y (Sum.inl α))) * θ (fun r => A.symm Y (Sum.inr r)) =
        ((volume (parallelepiped fun b : ι₁ ⊕ ι₂ => A (Pi.single b (1 : ℝ)))).toReal : ℂ) *
          ((∏ α, (-Complex.exp (z α * a α) / z α)) * ∫ y, θ y) := by
  obtain ⟨hi, hI⟩ := integrable_and_integral_sum_pi_prod
    (h₁ := fun α => (Ioi (a α)).indicator fun t : ℝ => Complex.exp (z α * t)) (h₂ := θ)
    (fun α => (integrable_and_integral_indicator_Ioi_cexp (hz α) (a α)).1) hθ
  obtain ⟨hi', hI'⟩ := integrable_and_integral_comp_linearEquiv_symm A hi
  refine ⟨hi', ?_⟩
  rw [hI', hI]
  congr 2
  exact Finset.prod_congr rfl fun α _ =>
    (integrable_and_integral_indicator_Ioi_cexp (hz α) (a α)).2

/-- The function `Θ` of `integrable_and_integral_orthant_exp_comp_symm` is measurable when `θ`
is. -/
theorem measurable_orthant_exp_comp_symm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {n : ℕ}
    (A : ((ι₁ ⊕ ι₂) → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (a : ι₁ → ℝ) (z : ι₁ → ℂ) {θ : (ι₂ → ℝ) → ℂ}
    (hθ : Measurable θ) :
    Measurable (fun Y : Fin n → ℝ =>
      (∏ α, (Ioi (a α)).indicator (fun t : ℝ => Complex.exp (z α * t))
        (A.symm Y (Sum.inl α))) * θ (fun r => A.symm Y (Sum.inr r))) := by
  have hA : Continuous fun Y : Fin n → ℝ => A.symm Y :=
    (A.symm.toContinuousLinearEquiv).continuous
  have hcoord : ∀ b : ι₁ ⊕ ι₂, Measurable fun Y : Fin n → ℝ => A.symm Y b := fun b =>
    ((continuous_apply b).comp hA).measurable
  refine Measurable.mul (Finset.measurable_prod _ fun α _ => ?_) ?_
  · have hm : Measurable ((Ioi (a α)).indicator fun t : ℝ => Complex.exp (z α * t)) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).measurable.indicator measurableSet_Ioi
    exact hm.comp (hcoord (Sum.inl α))
  · exact hθ.comp (measurable_pi_iff.mpr fun r => hcoord (Sum.inr r))

end Langlands.Analysis
