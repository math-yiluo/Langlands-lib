import Langlands.Representation.Archimedean.RankOneNullProductTest
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.Pi

/-! # Fiber integration for the positive null orbit box -/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions
open Langlands.Analysis Langlands.HarmonicAnalysis

namespace Langlands.Archimedean

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Opens X} {l r : ℝ}

/-- Integrating a test over the two coordinates of the orbit box is the
iterated interval integral in the `u` and `y` coordinates. -/
theorem productFiberIntegralTest_rankOneNullOrbit (hlr : l ≤ r)
    (g : 𝓓(productTestDomain U (openIntervalBox 2 l r), F)) (z : X) :
    productFiberIntegralTest volume g z = ∫ u in l..r, ∫ y in l..r, g (z, ![u, y]) := by
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  let G : ℝ × ℝ → F := fun t => g (z, e.symm t)
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hg : Integrable (fun t : Fin 2 → ℝ => g (z, t)) := by
    apply (g.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (g.hasCompactSupport.image continuous_snd)
    intro t ht
    exact ⟨(z, t), subset_tsupport g ht, rfl⟩
  have hG : Integrable G (volume : Measure (ℝ × ℝ)) :=
    he.symm.integrable_comp_of_integrable hg
  have hzero (t : ℝ × ℝ) (ht : t ∉ Ioc l r ×ˢ Ioc l r) : G t = 0 := by
    apply g.zero_on_compl
    intro p
    have h := mem_openIntervalBox.mp (mem_productTestDomain.mp p).2
    exact ht ⟨⟨(h 0).1, (h 0).2.le⟩, ⟨(h 1).1, (h 1).2.le⟩⟩
  have hG' : Integrable G ((volume : Measure ℝ).restrict (Ioc l r) |>.prod
      ((volume : Measure ℝ).restrict (Ioc l r))) := by
    rw [Measure.prod_restrict]
    exact hG.integrableOn
  rw [productFiberIntegralTest_apply]
  calc
    _ = ∫ t : ℝ × ℝ, G t := he.symm.integral_comp' (fun y => g (z, y)) |>.symm
    _ = ∫ t in Ioc l r ×ˢ Ioc l r, G t := (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = _ := by
      change (∫ t, G t ∂(((volume : Measure ℝ).prod volume).restrict (Ioc l r ×ˢ Ioc l r))) = _
      rw [← Measure.prod_restrict, integral_prod G hG', intervalIntegral.integral_of_le hlr]
      apply integral_congr_ae
      filter_upwards with u
      rw [intervalIntegral.integral_of_le hlr]
      rfl

local notation "I" => rankOneNullOrbitInterval l r

/-- The orbit mass of two profiles for the density `du dy/u`. -/
def rankOneNullOrbitMass (η ζ : 𝓓(I, ℝ)) : ℂ :=
  (∫ u in l..r, (u : ℂ)⁻¹ * (η u : ℂ)) * (∫ y in l..r, (ζ y : ℂ))

private theorem intervalIntegral_test_ofReal (hlr : l ≤ r) (g : 𝓓(I, ℝ)) :
    (∫ u in l..r, (g u : ℂ)) = ((∫ u, g u : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_of_le hlr, integral_Ioc_eq_integral_Ioo, integral_complex_ofReal]
  congr 1
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => g.zero_on_compl hx)

/-- On a positive orbit interval there are profiles of orbit mass one. -/
theorem exists_rankOneNullOrbitProfiles_mass_one (hl : 0 < l) (hlr : l < r) :
    ∃ η ζ : 𝓓(I, ℝ), rankOneNullOrbitMass η ζ = 1 := by
  have hm : (l + r) / 2 ∈ I := ⟨by linarith, by linarith⟩
  obtain ⟨χ, _, hχ⟩ := exists_normalized_smoothTest volume hm
  let η := localScalarMultiplierCLM (contDiffOn_id (𝕜 := ℝ) (n := ∞) (s := (I : Set ℝ))) χ
  refine ⟨η, χ, ?_⟩
  have hη : (∫ u in l..r, (u : ℂ)⁻¹ * (η u : ℂ)) = ∫ u in l..r, (χ u : ℂ) := by
    rw [intervalIntegral.integral_of_le hlr.le, intervalIntegral.integral_of_le hlr.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    change (u : ℂ)⁻¹ * (η u : ℂ) = (χ u : ℂ)
    rw [show η u = χ u * u from localScalarMultiplierCLM_apply _ _ _, Complex.ofReal_mul]
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hl.trans hu.1).ne'
    rw [mul_comm (χ u : ℂ) (u : ℂ), ← mul_assoc, inv_mul_cancel₀ hu', one_mul]
  rw [rankOneNullOrbitMass, hη, intervalIntegral_test_ofReal hlr.le, hχ]
  norm_num

local notation "Q" => openIntervalBox 2 l r
local notation "W" => productTestDomain U Q

theorem ofReal_productFiberIntegralTest_rankOneNullOrbit_congr (hlr : l ≤ r)
    {g : 𝓓(W, ℝ)} {z : X} {G : ℝ → ℝ → ℂ}
    (hg : ∀ u ∈ Ioo l r, ∀ y ∈ Ioo l r, (g (z, ![u, y]) : ℂ) = G u y) :
    (productFiberIntegralTest volume g z : ℂ) = ∫ u in l..r, ∫ y in l..r, G u y := by
  rw [productFiberIntegralTest_rankOneNullOrbit hlr]
  calc
    _ = ∫ u in l..r, ∫ y in l..r, (g (z, ![u, y]) : ℂ) := by
      simp_rw [intervalIntegral.integral_ofReal]
    _ = _ := by
      rw [intervalIntegral.integral_of_le hlr, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hlr, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      change (∫ y in l..r, (g (z, ![u, y]) : ℂ)) = ∫ y in l..r, G u y
      rw [intervalIntegral.integral_of_le hlr, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hlr, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo (hg u hu)

/-- Convert wave evaluations on a null orbit box to the radial transpose. -/
theorem ofReal_productFiberIntegralTest_rankOneNullWave
    (hl : 0 < l) (hlr : l ≤ r) (η ζ : 𝓓(I, ℝ))
    (ϕ : ℝ → ℂ) (hϕ : ContDiff ℝ 2 ϕ) (q : ℝ)
    {z : X} {g : 𝓓(W, ℝ)} (k : ℂ)
    (hg : ∀ u ∈ Ioo l r, ∀ y ∈ Ioo l r,
      (g (z, ![u, y]) : ℂ) =
        k * ((u : ℂ)⁻¹ * rankOneNullWave
          (fun s t w => (η s : ℂ) * (ζ w : ℂ) * ϕ (rankOneNullQuadratic s t w))
          u ((q - y ^ 2) / u) y)) :
    (productFiberIntegralTest volume g z : ℂ) =
      k * (rankOneNullOrbitMass η ζ * rankOneRadialTranspose ϕ q) := by
  let ηC : ℝ → ℂ := fun u => η u
  let ζC : ℝ → ℂ := fun y => ζ y
  have hη : ContDiff ℝ 1 ηC := Complex.ofRealCLM.contDiff.comp (η.contDiff.of_le (by simp))
  have hζ : ContDiff ℝ 2 ζC := Complex.ofRealCLM.contDiff.comp (ζ.contDiff.of_le (by simp))
  have hsl : l ∉ tsupport ζ := fun h => (ζ.tsupport_subset h).1.false
  have hsr : r ∉ tsupport ζ := fun h => (ζ.tsupport_subset h).2.false
  have hsub : tsupport ζC ⊆ tsupport ζ := tsupport_comp_subset (g := Complex.ofReal) (by simp) _
  have hw := integral_rankOneNullWave_eq_rankOneRadialTranspose hl hlr ηC ζC ϕ hη hζ hϕ
    (by simp [ηC, η.zero_on_compl (show l ∉ I from fun h => h.1.false)])
    (by simp [ηC, η.zero_on_compl (show r ∉ I from fun h => h.2.false)])
    (by simp [ζC, image_eq_zero_of_notMem_tsupport hsl])
    (by simp [ζC, image_eq_zero_of_notMem_tsupport hsr])
    (deriv_of_notMem_tsupport (fun h => hsl (hsub h)))
    (deriv_of_notMem_tsupport (fun h => hsr (hsub h))) q
  rw [ofReal_productFiberIntegralTest_rankOneNullOrbit_congr hlr hg]
  have hmul (u : ℝ) :
      (∫ y in l..r, k * ((u : ℂ)⁻¹ * rankOneNullWave
        (fun s t w => ηC s * ζC w * ϕ (rankOneNullQuadratic s t w)) u ((q - y ^ 2) / u) y)) =
      k * (∫ y in l..r, (u : ℂ)⁻¹ * rankOneNullWave
        (fun s t w => ηC s * ζC w * ϕ (rankOneNullQuadratic s t w)) u ((q - y ^ 2) / u) y) :=
    intervalIntegral.integral_const_mul k _
  change (∫ u in l..r, ∫ y in l..r, k * ((u : ℂ)⁻¹ * rankOneNullWave
      (fun s t w => ηC s * ζC w * ϕ (rankOneNullQuadratic s t w)) u ((q - y ^ 2) / u) y)) = _
  simp_rw [hmul]
  rw [intervalIntegral.integral_const_mul, hw]
  rfl

variable [FiniteDimensional ℝ X]

/-- Multiply a product test in the null orbit box by its orbit density `1/u`. -/
def rankOneNullWeightedProductTest (hl : 0 < l)
    (η ζ : 𝓓(I, ℝ)) : 𝓓(U, ℝ) →L[ℝ] 𝓓(W, ℝ) :=
  let u := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
    (ContinuousLinearMap.snd ℝ X (Fin 2 → ℝ))
  let h := u.contDiff.contDiffOn.inv (s := (W : Set (X × (Fin 2 → ℝ)))) (fun _p hp =>
    (hl.trans ((mem_openIntervalBox.mp (mem_productTestDomain.mp hp).2 0).1)).ne')
  (localScalarMultiplierCLM h).comp
    (productKernelTestCLM
      (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) (rankOneNullOrbitProductTest η ζ)))

theorem rankOneNullWeightedProductTest_apply (hl : 0 < l)
    (η ζ : 𝓓(I, ℝ)) (ϕ : 𝓓(U, ℝ)) (z : X) (u y : ℝ) :
    rankOneNullWeightedProductTest hl η ζ ϕ (z, ![u, y]) =
      u⁻¹ * (η u * ζ y * ϕ z) := by
  rw [rankOneNullWeightedProductTest, ContinuousLinearMap.comp_apply, localScalarMultiplierCLM_apply,
    productKernelTestCLM_apply]
  change rankOneNullOrbitProductTest η ζ ![u, y] * ϕ z * u⁻¹ = _
  rw [rankOneNullOrbitProductTest_apply]
  change η u * ζ y * ϕ z * u⁻¹ = _
  ring

theorem ofReal_productFiberIntegralTest_rankOneNullWeightedProductTest (hl : 0 < l) (hlr : l ≤ r)
    (η ζ : 𝓓(I, ℝ)) (ϕ : 𝓓(U, ℝ)) (z : X) :
    (productFiberIntegralTest volume (rankOneNullWeightedProductTest hl η ζ ϕ) z : ℂ) =
      rankOneNullOrbitMass η ζ * (ϕ z : ℂ) := by
  rw [ofReal_productFiberIntegralTest_rankOneNullOrbit_congr hlr
    (G := fun u y => (((u : ℂ)⁻¹ * (η u : ℂ)) * (ζ y : ℂ)) * (ϕ z : ℂ)) (by
      intro u _ y _
      rw [rankOneNullWeightedProductTest_apply]
      push_cast
      ring)]
  simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const, rankOneNullOrbitMass]

end Langlands.Archimedean
