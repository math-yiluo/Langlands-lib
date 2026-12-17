import Langlands.Covering.KazhdanPatterson.KPArchTestSquareStatement
import Langlands.Representation.Archimedean.UnitaryRegularization
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrated anti-genuine square tests -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Archimedean
open scoped ContDiff Manifold InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

omit [FiniteDimensional ℝ E] in
/-- Inversion converts the convolution against the inverse measure into a
left Haar correlation. -/
theorem kpManifoldCorrelation_apply (s : ManifoldTestFunction 𝓘(ℝ, E) G) (x : G) :
    (kpManifoldCorrelation μ s).val x = ∫ y, star (s.val y) * s.val (y * x) ∂μ := by
  change (∫ a, star (s.val a⁻¹) * s.val (a⁻¹ * x) ∂Measure.map (MeasurableEquiv.inv G) μ) = _
  rw [integral_map_equiv]
  simp

section Integration

variable [SecondCountableTopology G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : G →* (H →L[ℂ] H)) (hπ : IsContinuousRepresentation π)
  (hu : ∀ g v w, ⟪π g v, π g w⟫_ℂ = ⟪v, w⟫_ℂ)

local notation "T" => integratedManifoldTestAction 𝓘(ℝ, E) π hπ μ
local notation "Test" => ManifoldTestFunction 𝓘(ℝ, E) G

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [CompleteSpace H] in
include hπ in
private theorem squareOrbit_integrable (f : Test) (x : H) :
    Integrable (fun a => f.val a • π a x) μ := by
  have h : Continuous (fun a => π a x) := hπ.comp (continuous_id.prodMk continuous_const)
  exact (f.contMDiff.continuous.smul h).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] in
include hu in
private theorem squareAdjoint_integral (f : Test) (y : H) :
    (T f).adjoint y = ∫ a, star (f.val a) • π a⁻¹ y ∂μ := by
  have hy : Continuous (fun a => π a y) := hπ.comp (continuous_id.prodMk continuous_const)
  apply ext_inner_right ℂ
  intro z
  let L : H →L[ℝ] ℂ := (RCLike.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp
    ((innerSL ℂ z).restrictScalars ℝ)
  have hL (v : H) : L v = inner ℂ v z := inner_conj_symm v z
  have hgi : Integrable (fun a => star (f.val a) • π a⁻¹ y) μ := by
    have hf : Continuous (fun a => star (f.val a)) := continuous_star.comp f.contMDiff.continuous
    have hf' : HasCompactSupport (fun a => star (f.val a)) := f.hasCompactSupport.comp_left (star_zero ℂ)
    exact Continuous.integrable_of_hasCompactSupport
      (hf.smul (hy.comp continuous_inv)) hf'.smul_right
  rw [ContinuousLinearMap.adjoint_inner_left, integratedManifoldTestAction_apply, ← hL]
  change (innerSL ℂ y) (∫ a, f.val a • π a z ∂μ) =
    L (∫ a, star (f.val a) • π a⁻¹ y ∂μ)
  rw [← (innerSL ℂ y).integral_comp_comm (squareOrbit_integrable μ π hπ f z),
    ← L.integral_comp_comm hgi]
  apply integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  have hi : π a (π a⁻¹ y) = y := by
    change (π a * π a⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have hinner : ⟪π a⁻¹ y, z⟫_ℂ = ⟪y, π a z⟫_ℂ := by
    simpa only [hi] using (hu a (π a⁻¹ y) z).symm
  simp only [innerSL_apply_apply, hL, inner_smul_right, inner_smul_left, starRingEnd_apply,
    star_star, hinner]

omit [FiniteDimensional ℝ E] in
include hu in
/-- Integrating a left Haar correlation against a unitary representation gives
an adjoint times the original operator. -/
theorem integrated_kpManifoldCorrelation (f : Test) :
    T (kpManifoldCorrelation μ f) = (T f).adjoint.comp (T f) := by
  apply ContinuousLinearMap.ext
  intro x
  have hx : Continuous (fun a => π a x) := hπ.comp (continuous_id.prodMk continuous_const)
  let k : G × G → ℂ := fun q => star (f.val q.1) * f.val (q.1 * q.2)
  have hcf : Integrable (fun a => star (f.val a)) μ :=
    (continuous_star.comp f.contMDiff.continuous).integrable_of_hasCompactSupport
      (f.hasCompactSupport.comp_left (star_zero ℂ))
  have hk : Integrable k (μ.prod μ) :=
    (measurePreserving_prod_mul μ μ).integrable_comp_of_integrable
      (hcf.mul_prod (f.contMDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport))
  have hv : Integrable (fun q : G × G => k q • π q.2 x) (μ.prod μ) := by
    refine (hk.norm.mul_const ‖x‖).mono' (hk.aestronglyMeasurable.smul
      hx.aestronglyMeasurable.comp_snd) ?_
    filter_upwards [] with q
    simp only [norm_smul, norm_apply_of_preserves_inner π hu, le_refl]
  have hini (a : G) : (∫ z, k (a, z) • π z x ∂μ) =
      star (f.val a) • π a⁻¹ (T f x) := by
    rw [← integral_mul_left_eq_self (fun z => k (a, z) • π z x) a⁻¹,
      integratedManifoldTestAction_apply, ← (π a⁻¹).integral_comp_comm (squareOrbit_integrable μ π hπ f x), ← integral_smul]
    apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [k, mul_inv_cancel_left, map_mul, mul_apply_eq_comp,
      map_smul, mul_smul]
  rw [integratedManifoldTestAction_apply, ContinuousLinearMap.comp_apply, squareAdjoint_integral μ π hπ hu]
  calc
    (∫ g, (kpManifoldCorrelation μ f).val g • π g x ∂μ) =
        ∫ g, ∫ a, k (a, g) • π g x ∂μ ∂μ := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      rw [kpManifoldCorrelation_apply]
      exact (integral_smul_const (fun a => k (a, g)) (π g x)).symm
    _ = ∫ a, ∫ g, k (a, g) • π g x ∂μ ∂μ := (integral_integral_swap hv).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hini)

end Integration

/-- A single anti-genuine test represents a positive square simultaneously on
all genuine unitary actions. -/
theorem kpArchTestSquare_spec : KPArchTestSquareStatement := by
  intro E _ _ _ G _ _ _ _ _ _ _ _ _ _ μ _ A _ _ j ε s
  let f := kpManifoldCorrelation μ s
  have hform (x : G) : (kpArchTestSquare μ j ε s).val x =
      (Fintype.card A : ℂ)⁻¹ * ∑ a : A, (ε a : ℂ) * f.val (j a * x) := by
    simp only [kpArchTestSquare, Submodule.coe_smul_of_tower, Submodule.coe_sum,
      Pi.smul_apply, Finset.sum_apply, leftTranslateManifoldTest_apply, inv_inv, smul_eq_mul, f]
  refine ⟨fun x => ?_, fun a x => ?_, ?_⟩
  · simpa only [f, kpManifoldCorrelation_apply] using hform x
  · rw [hform, hform, mul_left_comm (ε a : ℂ)⁻¹, Finset.mul_sum _ _ (ε a : ℂ)⁻¹]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight a) _ _ (fun b => ?_)
    simp only [show Equiv.mulRight a b = b * a from rfl, map_mul, Units.val_mul, mul_assoc]
    rw [mul_left_comm (ε a : ℂ)⁻¹, inv_mul_cancel_left₀ (Units.ne_zero _)]
  · intro H _ _ _ π hπ hu hg
    let T := integratedManifoldTestAction 𝓘(ℝ, E) π hπ μ
    have hterm (a : A) : (ε a : ℂ) • T (leftTranslateManifoldTest 𝓘(ℝ, E) (j a)⁻¹ f) = T f := by
      apply ContinuousLinearMap.ext
      intro v
      rw [smul_apply, integratedManifoldTestAction_leftTranslate,
        ContinuousLinearMap.comp_apply, ← map_inv, hg, map_inv, Units.val_inv_eq_inv_val,
        smul_smul, mul_inv_cancel₀ (Units.ne_zero _), one_smul]
    change T (kpArchTestSquare μ j ε s) = _
    rw [← integrated_kpManifoldCorrelation μ π hπ hu, kpArchTestSquare, map_smul, map_sum]
    have hc : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [map_smul, ← show f = kpManifoldCorrelation μ s from rfl, hterm,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
    rfl

end Langlands.KazhdanPatterson
