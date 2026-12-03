import Langlands.HarmonicAnalysis.SchwartzBruhatProduct
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Product integration for an upper-corner zeta calculation -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Filter Set
open Langlands.HarmonicAnalysis
open scoped ENNReal NNReal

section ChangeOfVariables

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A measurable substitution in the second coordinate with a fiberwise Haar scaling
pushes the product measure to the product with the corresponding density in the first
coordinate. -/
theorem map_prodFiber_eq_withDensity (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (T : X → Y → Y) (hT : Measurable fun p : X × Y => T p.1 p.2)
    (w : X → ℝ≥0) (hw : Measurable w) (hmap : ∀ x, ν.map (T x) = w x • ν) :
    (μ.prod ν).map (fun p : X × Y => (p.1, T p.1 p.2)) =
      (μ.prod ν).withDensity (fun p => (w p.1 : ℝ≥0∞)) := by
  have hw' : Measurable fun x => (w x : ℝ≥0∞) := hw.coe_nnreal_ennreal
  rw [← prod_withDensity_left hw']
  ext s hs
  have hP := measurable_fst.prodMk hT
  rw [Measure.map_apply hP hs, Measure.prod_apply (hP hs), Measure.prod_apply hs,
    lintegral_withDensity_eq_lintegral_mul μ hw' (measurable_measure_prodMk_left hs)]
  apply lintegral_congr
  intro x
  have hm : Measurable (T x) := hT.comp (measurable_const.prodMk measurable_id)
  have he := congrArg (fun m : Measure Y => m (Prod.mk x ⁻¹' s)) (hmap x)
  rw [Measure.map_apply hm (measurable_prodMk_left hs), Measure.smul_apply] at he
  exact he

/-- A fiberwise substitution transfers both absolute integrability and the integral by
multiplying the transformed integrand by the fiber density. The outer variable is unchanged. -/
theorem integrable_integral_prodFiber {W : Type*} [MeasurableSpace W] (η : Measure W)
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    (T : X → Y → Y) (hT : Measurable fun p : X × Y => T p.1 p.2)
    (w : X → ℝ≥0) (hw : Measurable w) (hmap : ∀ x, ν.map (T x) = w x • ν)
    (f : W × (X × Y) → ℂ) (hf : Measurable f) :
    let ρ := η.prod (μ.prod ν)
    (Integrable (fun p : W × (X × Y) => f (p.1, (p.2.1, T p.2.1 p.2.2))) ρ ↔
      Integrable (fun p : W × (X × Y) => (w p.2.1 : ℝ) • f p) ρ) ∧
    (∫ p : W × (X × Y), f (p.1, (p.2.1, T p.2.1 p.2.2)) ∂ρ) =
      ∫ p : W × (X × Y), (w p.2.1 : ℝ) • f p ∂ρ := by
  let ρ := η.prod (μ.prod ν)
  let P (p : X × Y) := (p.1, T p.1 p.2)
  have hP : Measurable P := measurable_fst.prodMk hT
  let g : W × (X × Y) → W × (X × Y) := Prod.map id P
  have hg : Measurable g := measurable_id.prodMap hP
  have hwP : Measurable (fun p : X × Y => (w p.1 : ℝ≥0∞)) :=
    hw.coe_nnreal_ennreal.comp measurable_fst
  have hρ : ρ.map g = ρ.withDensity (fun p => (w p.2.1 : ℝ≥0∞)) := by
    change (η.prod (μ.prod ν)).map (Prod.map id P) = _
    rw [← Measure.map_prod_map _ _ measurable_id hP, Measure.map_id,
      show (μ.prod ν).map P = _ from map_prodFiber_eq_withDensity μ ν T hT w hw hmap,
      prod_withDensity_right hwP]
  have hwQ : Measurable (fun p : W × (X × Y) => w p.2.1) :=
    hw.comp (measurable_fst.comp measurable_snd)
  constructor
  · have hi := integrable_map_measure (μ := ρ) (g := f)
      hf.aestronglyMeasurable hg.aemeasurable
    rw [hρ] at hi
    exact hi.symm.trans (integrable_withDensity_iff_integrable_smul hwQ)
  · change (∫ p, f (g p) ∂ρ) = _
    rw [← integral_map hg.aemeasurable hf.aestronglyMeasurable, hρ]
    exact integral_withDensity_eq_integral_smul hwQ f

end ChangeOfVariables

section TensorIntegration

variable {A D U X Y : Type*} [TopologicalSpace A] [T2Space A] [TopologicalSpace D] [T2Space D]
  [TopologicalSpace U] [T2Space U] [MeasurableSpace U] [OpensMeasurableSpace U]
  [MeasurableSpace X] [MeasurableSpace Y]

variable (μX : Measure X) (μY : Measure Y) (ν : Measure U) [SFinite μY] [SFinite ν]
  [IsFiniteMeasureOnCompacts ν]
variable (a : X → A) (d : Y → D)

omit [SFinite μY] [SFinite ν] in
/-- Pointwise-in-test absolute convergence on the two blocks implies eventual absolute
convergence with a joint Schwartz–Bruhat test and an extra Haar-integrated coordinate. -/
theorem eventually_integrable_schwartzProduct {S : Type*} (L : Filter S)
    (b₁ : S → X → ℂ) (b₂ : S → Y → ℂ)
    (h₁ : ∀ α : SchwartzBruhat A, ∀ᶠ s in L,
      Integrable (fun x => α (a x) * b₁ s x) μX)
    (h₂ : ∀ β : SchwartzBruhat D, ∀ᶠ s in L,
      Integrable (fun y => β (d y) * b₂ s y) μY)
    (Φ : SchwartzBruhat ((A × D) × U)) :
    ∀ᶠ s in L, Integrable (fun p : (X × Y) × U =>
      Φ ((a p.1.1, d p.1.2), p.2) * (b₁ s p.1.1 * b₂ s p.1.2)) ((μX.prod μY).prod ν) := by
  obtain ⟨N, γ, τ, hΦ⟩ := Φ.exists_tensor_expansion
  have hγ (i : Fin N) : ∀ᶠ s in L, Integrable (fun p : X × Y =>
      γ i (a p.1, d p.2) * (b₁ s p.1 * b₂ s p.2)) (μX.prod μY) := by
    obtain ⟨M, α, β, hγ⟩ := (γ i).exists_tensor_expansion
    have H₁ : ∀ᶠ s in L, ∀ j, Integrable (fun x => α j (a x) * b₁ s x) μX :=
      eventually_all.mpr fun j => h₁ (α j)
    have H₂ : ∀ᶠ s in L, ∀ j, Integrable (fun y => β j (d y) * b₂ s y) μY :=
      eventually_all.mpr fun j => h₂ (β j)
    filter_upwards [H₁, H₂] with s hAs hDs
    have hsum : (fun p : X × Y => γ i (a p.1, d p.2) * (b₁ s p.1 * b₂ s p.2)) =
        fun p => ∑ j, (α j (a p.1) * b₁ s p.1) * (β j (d p.2) * b₂ s p.2) := by
      funext p
      rw [hγ, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    exact integrable_finsetSum _ fun j _ => (hAs j).smul_prod (hDs j)
  filter_upwards [eventually_all.mpr hγ] with s h
  have H : (fun p : (X × Y) × U => Φ ((a p.1.1, d p.1.2), p.2) * (b₁ s p.1.1 * b₂ s p.1.2)) =
      fun p => ∑ i, (γ i (a p.1.1, d p.1.2) * (b₁ s p.1.1 * b₂ s p.1.2)) * τ i p.2 := by
    funext p
    rw [hΦ, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [H]
  exact integrable_finsetSum _ fun i _ => (h i).smul_prod ((τ i).integrable ν)

/-- Once a joint zeta integrand is absolutely integrable, a finite tensor expansion of
its upper marginal gives the integral as a sum of products of block integrals. -/
theorem integral_schwartzProduct_marginal [SFinite μX]
    (b₁ : X → ℂ) (b₂ : Y → ℂ) (Φ : SchwartzBruhat ((A × D) × U))
    (hΦ : Integrable (fun p : (X × Y) × U =>
      Φ ((a p.1.1, d p.1.2), p.2) * (b₁ p.1.1 * b₂ p.1.2)) ((μX.prod μY).prod ν))
    {N : ℕ} (α : Fin N → SchwartzBruhat A) (β : Fin N → SchwartzBruhat D) (c : ℂ)
    (hm : ∀ x y, (∫ z, Φ ((a x, d y), z) ∂ν) = c * ∑ i, α i (a x) * β i (d y))
    (h₁ : ∀ i, Integrable (fun x => α i (a x) * b₁ x) μX)
    (h₂ : ∀ i, Integrable (fun y => β i (d y) * b₂ y) μY) :
    (∫ p : (X × Y) × U, Φ ((a p.1.1, d p.1.2), p.2) * (b₁ p.1.1 * b₂ p.1.2)
      ∂(μX.prod μY).prod ν) =
      c * ∑ i, (∫ x, α i (a x) * b₁ x ∂μX) * (∫ y, β i (d y) * b₂ y ∂μY) := by
  rw [integral_prod _ hΦ]
  have h : (fun p : X × Y => ∫ z, Φ ((a p.1, d p.2), z) * (b₁ p.1 * b₂ p.2) ∂ν) =
      fun p => c * ∑ i, (α i (a p.1) * b₁ p.1) * (β i (d p.2) * b₂ p.2) := by
    funext p
    rw [integral_mul_const, hm, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hI (i : Fin N) : Integrable (fun p : X × Y =>
      (α i (a p.1) * b₁ p.1) * (β i (d p.2) * b₂ p.2)) (μX.prod μY) :=
    (h₁ i).smul_prod (h₂ i)
  rw [h, integral_const_mul, integral_finsetSum _ (fun i _ => hI i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_prod_mul (μ := μX) (ν := μY)
    (fun x : X => α i (a x) * b₁ x) (fun y : Y => β i (d y) * b₂ y)

end TensorIntegration

end Langlands.GodementJacquet.SimpleAlgebra
