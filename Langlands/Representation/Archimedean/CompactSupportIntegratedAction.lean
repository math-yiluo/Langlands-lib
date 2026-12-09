import Langlands.Representation.RealReductive.Representation
import Langlands.Representation.Archimedean.GardingKernelOperations
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrated action on continuous compactly supported functions -/

noncomputable section

open Function MeasureTheory Set
open scoped CompactlySupported ContDiff Manifold Pointwise

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : G →* (E →L[ℂ] E)) (hπ : IsContinuousRepresentation π)

include hπ in
/-- The operator norms of a jointly continuous action are bounded on a compact set. -/
theorem exists_nonneg_opNorm_bound_on_compact {S : Set G} (hS : IsCompact S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ S, ‖π g‖ ≤ B := by
  obtain ⟨B, hB⟩ := banach_steinhaus (g := fun g : S => π g.val) (fun x => by
    have hc : Continuous (fun g : G => π g x) :=
      hπ.comp (continuous_id.prodMk continuous_const)
    obtain ⟨b, hb⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨b, fun g => hb g.val g.property⟩)
  exact ⟨max B 0, le_max_right _ _, fun g hg => (hB ⟨g, hg⟩).trans (le_max_left _ _)⟩

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

omit [CompleteSpace E] in
include hπ in
theorem integrable_compactSupport_action (f : C_c(G, ℂ)) (x : E) :
    Integrable (fun g => f g • π g x) μ :=
  (f.continuous.smul
    (hπ.comp (continuous_id.prodMk (continuous_const :
      Continuous (fun _ : G => x))))).integrable_of_hasCompactSupport
    f.hasCompactSupport.smul_right

omit [CompleteSpace E] in
private theorem integratedAction_bound_aux (f : C_c(G, ℂ)) {S : Set G}
    (hfS : tsupport f ⊆ S) {B : ℝ} (hπB : ∀ g ∈ S, ‖π g‖ ≤ B) (x : E) :
    ‖∫ g, f g • π g x ∂μ‖ ≤ ((∫ g, ‖f g‖ ∂μ) * B) * ‖x‖ := by
  have hf := f.continuous.norm.integrable_of_hasCompactSupport
    (f.hasCompactSupport.comp_left norm_zero) (μ := μ)
  calc
    _ ≤ ∫ g, ‖f g‖ * (B * ‖x‖) ∂μ := by
      apply norm_integral_le_of_norm_le (hf.mul_const _)
      filter_upwards with g
      rw [norm_smul]
      by_cases hg : g ∈ S
      · exact mul_le_mul_of_nonneg_left
          ((π g).le_opNorm x |>.trans
            (mul_le_mul_of_nonneg_right (hπB g hg) (norm_nonneg x))) (norm_nonneg _)
      · simp [(image_eq_zero_of_notMem_tsupport (fun h => hg (hfS h)) : f g = 0)]
    _ = _ := by rw [integral_mul_const, mul_assoc]

/-- Integrating a continuous compactly supported weight against a jointly continuous
action gives a bounded operator. -/
def integratedCompactSupportAction : C_c(G, ℂ) →ₗ[ℂ] (E →L[ℂ] E) where
  toFun f := by
    let T : E →ₗ[ℂ] E :=
      { toFun := fun x => ∫ g, f g • π g x ∂μ
        map_add' x y := by
          simp only [map_add, smul_add]
          exact integral_add (integrable_compactSupport_action π hπ μ f x)
            (integrable_compactSupport_action π hπ μ f y)
        map_smul' c x := by
          simp only [map_smul, RingHom.id_apply]
          simp_rw [smul_comm (f _) c, integral_smul] }
    apply T.mkContinuousOfExistsBound
    obtain ⟨B, _, hπB⟩ := exists_nonneg_opNorm_bound_on_compact π hπ f.hasCompactSupport
    exact ⟨(∫ g, ‖f g‖ ∂μ) * B, integratedAction_bound_aux π μ f Subset.rfl hπB⟩
  map_add' f g := by
    ext1 x
    change (∫ y, (f y + g y) • π y x ∂μ) = _
    simp only [add_smul, integral_add (integrable_compactSupport_action π hπ μ f x)
      (integrable_compactSupport_action π hπ μ g x)]
    rfl
  map_smul' c f := by
    ext1 x
    change (∫ y, (c * f y) • π y x ∂μ) = _
    simp only [mul_smul, integral_smul]
    rfl

@[simp]
theorem integratedCompactSupportAction_apply (f : C_c(G, ℂ)) (x : E) :
    integratedCompactSupportAction π hπ μ f x = ∫ g, f g • π g x ∂μ := rfl

/-- The operator norm is bounded by the `L¹` norm of the weight times the uniform
bound for the action on the support. -/
theorem norm_integratedCompactSupportAction_le (f : C_c(G, ℂ)) {S : Set G}
    (hfS : tsupport f ⊆ S)
    {B : ℝ} (hB : 0 ≤ B) (hπB : ∀ g ∈ S, ‖π g‖ ≤ B) :
    ‖integratedCompactSupportAction π hπ μ f‖ ≤ (∫ g, ‖f g‖ ∂μ) * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (integral_nonneg (fun _ =>
    norm_nonneg _)) hB) fun x => ?_
  exact integratedAction_bound_aux π μ f hfS hπB x

section Convolution

variable [IsTopologicalGroup G] [SecondCountableTopology G]
  [SFinite μ] [μ.IsMulLeftInvariant]

/-- The integrated action multiplies under convolution of compactly supported
weights. The convolution identity uses only left invariance of the measure. -/
theorem integratedCompactSupportAction_convolution (f g h : C_c(G, ℂ))
    (hconv : ∀ x, h x = ∫ a, f a * g (a⁻¹ * x) ∂μ) :
    integratedCompactSupportAction π hπ μ h =
      (integratedCompactSupportAction π hπ μ f).comp
        (integratedCompactSupportAction π hπ μ g) := by
  ext1 x
  simp only [integratedCompactSupportAction_apply, ContinuousLinearMap.comp_apply]
  let F (a b : G) : E := (f a * g (a⁻¹ * b)) • π b x
  have hF : Integrable (uncurry F) (μ.prod μ) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((f.continuous.comp continuous_fst).mul (g.continuous.comp
        (continuous_fst.inv.mul continuous_snd))).smul
          ((hπ.comp (continuous_id.prodMk continuous_const)).comp continuous_snd)
    · refine HasCompactSupport.intro
        (f.hasCompactSupport.prod (f.hasCompactSupport.mul g.hasCompactSupport)) ?_
      rintro ⟨a, b⟩ h
      change F a b = 0
      by_contra hn
      have ha : f a ≠ 0 := fun hz => hn (by simp [F, hz])
      have hb : g (a⁻¹ * b) ≠ 0 := fun hz => hn (by simp [F, hz])
      exact h ⟨subset_tsupport _ ha, Set.mem_mul.mpr
        ⟨a, subset_tsupport _ ha, a⁻¹ * b, subset_tsupport _ hb, mul_inv_cancel_left _ _⟩⟩
  have havg (a : G) :
      (∫ b, F a b ∂μ) = f a • π a (∫ b, g b • π b x ∂μ) := by
    rw [← integral_mul_left_eq_self (F a) a]
    have hF' (b : G) : F a (a * b) = f a • π a (g b • π b x) := by
      simp [F, map_mul, mul_smul]
    simp_rw [hF', integral_smul, ContinuousLinearMap.integral_comp_comm _
      (integrable_compactSupport_action π hπ μ g x)]
  calc
    (∫ b, h b • π b x ∂μ) = ∫ b, ∫ a, F a b ∂μ ∂μ := by
      simp_rw [hconv, ← integral_smul_const]
      rfl
    _ = ∫ a, ∫ b, F a b ∂μ ∂μ := (integral_integral_swap hF).symm
    _ = _ := by simp only [havg]

end Convolution

end Langlands.Archimedean
