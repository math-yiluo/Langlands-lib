import Langlands.Covering.KazhdanPatterson.KPFixedCentreSquareOperators
import Langlands.Analysis.NormalizedAverageApproximation
import Langlands.Analysis.SphericalIntegratedAction
import Langlands.Analysis.HilbertSchmidtProductTraceClassProof
import Langlands.Representation.Unitary.IntegratedActionLeftTranslationProof

/-! # Square tests from integrated actions on a locally compact group -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported ComplexConjugate Topology InnerProductSpace

variable {G E I T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [AddCommGroup T] [Module ℂ T] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsInvInvariant]
    (π : G →* (E →L[ℂ] E)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    (hc : ∀ x, Continuous (fun g => π g x))

/-- The test whose integrated operator is the adjoint of the one for `f`. -/
def kpSquareAdjoint (f : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun x := star (f x⁻¹)
  continuous_toFun := continuous_star.comp (f.continuous.comp continuous_inv)
  hasCompactSupport' := (f.hasCompactSupport.comp_isClosedEmbedding
    (Homeomorph.inv G).isClosedEmbedding).comp_left (star_zero ℂ)

/-- The correlation kernel for a single square test. -/
def kpSquareKernel (f : C_c(G, ℂ)) : C_c(G, ℂ) :=
  compactlySupportedMulConvolution μ (kpSquareAdjoint f) f

/-- The correlation integrates to the adjoint product. -/
theorem kpSquareKernel_action (f : C_c(G, ℂ)) :
    compactlySupportedIntegratedAction μ π hn hc (kpSquareKernel μ f) =
      (compactlySupportedIntegratedAction μ π hn hc f).adjoint.comp
        (compactlySupportedIntegratedAction μ π hn hc f) := by
  have hadj : compactlySupportedIntegratedAction μ π hn hc (kpSquareAdjoint f) =
      (compactlySupportedIntegratedAction μ π hn hc f).adjoint := by
    ext w
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm _ w,
      inner_compactlySupportedIntegratedAction, inner_compactlySupportedIntegratedAction,
      ← integral_conj, ← integral_inv_eq_self (fun g => kpSquareAdjoint f g * ⟪v, π g w⟫_ℂ) μ]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    have he := (LinearMap.norm_map_iff_inner_map_map (π g)).mp (hn g) v (π g⁻¹ w)
    have he' : π g (π g⁻¹ w) = w := by
      change (π g * π g⁻¹) w = w
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [he'] at he
    change star (f (g⁻¹)⁻¹) * ⟪v, π g⁻¹ w⟫_ℂ = conj (f g * ⟪w, π g v⟫_ℂ)
    rw [inv_inv, map_mul, inner_conj_symm, he]
    rfl
  rw [kpSquareKernel, compactlySupportedIntegratedAction_convolution, hadj]
  rfl

include hc in
omit [μ.IsInvInvariant] [LocallyCompactSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [CompleteSpace E] in
private theorem orbit_integrable (f : C_c(G, ℂ)) (x : E) :
    Integrable (fun g => f g • π g x) μ :=
  (f.continuous.smul (hc x)).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right

/-- Integrated action as a linear map on compactly supported tests. -/
def kpTestAction : C_c(G, ℂ) →ₗ[ℂ] (E →L[ℂ] E) where
  toFun := compactlySupportedIntegratedAction μ π hn hc
  map_add' f g := ContinuousLinearMap.ext fun x => by
    simp only [add_apply, compactlySupportedIntegratedAction_apply]
    rw [← integral_add (orbit_integrable μ π hc f x) (orbit_integrable μ π hc g x)]
    exact integral_congr_ae (ae_of_all _ fun a => add_smul (f a) (g a) (π a x))
  map_smul' c f := ContinuousLinearMap.ext fun x => by
    simp only [RingHom.id_apply, smul_apply, compactlySupportedIntegratedAction_apply]
    rw [← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun a => mul_smul c (f a) (π a x))

/-- A common test space closed under left translation and containing
normalized averages in every neighborhood of the identity. -/
def IsKPSquareTestSpace (f : T →ₗ[ℂ] C_c(G, ℂ)) : Prop :=
  (∀ a : G, ∀ t, ∃ s, ∀ g, f s g = f t (a⁻¹ * g)) ∧
  ∀ U ∈ 𝓝 (1 : G), ∃ t, Function.support (f t) ⊆ U ∧
    (∫ g, f t g ∂μ) = 1 ∧ (∫ g, ‖f t g‖ ∂μ) = 1

variable {H : I → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]

/-- Hilbert–Schmidt test operators for irreducible unitary actions yield
square systems by taking traces of the integrated correlations. -/
theorem IsKPSquareTestSpace.squareSystem {f : T →ₗ[ℂ] C_c(G, ℂ)} (hf : IsKPSquareTestSpace μ f)
    (σ : ∀ i, G →* (H i →L[ℂ] H i)) (hσ : ∀ i g x, ‖σ i g x‖ = ‖x‖)
    (hcont : ∀ i x, Continuous (fun g => σ i g x))
    (hi : ∀ i, Langlands.Archimedean.IsTopologicallyIrreducible (σ i))
    (hs : ∀ i t, IsHilbertSchmidt (compactlySupportedIntegratedAction μ (σ i) (hσ i) (hcont i) (f t))) :
    IsKPSquareSystem (fun i t => operatorTrace
      (compactlySupportedIntegratedAction μ (σ i) (hσ i) (hcont i) (kpSquareKernel μ (f t)))) := by
  simp_rw [kpSquareKernel_action]
  let A (i : I) := (kpTestAction μ (σ i) (hσ i) (hcont i)).comp f
  apply IsKPSquareOperatorFamily.squareSystem (σ := σ) (A := A)
  refine ⟨fun i g => (LinearMap.norm_map_iff_inner_map_map (σ i g)).mp (hσ i g), hi, ?_, ?_, ?_, ?_⟩
  · intro i hz
    let := (hi i).1
    obtain ⟨x, hx⟩ := exists_ne (0 : H i)
    let U := {g | ‖σ i g x - x‖ < ‖x‖ / 2}
    have hU : U ∈ 𝓝 (1 : G) := by
      apply (isOpen_lt ((hcont i x).sub continuous_const).norm continuous_const).mem_nhds
      change ‖σ i 1 x - x‖ < ‖x‖ / 2
      simpa using half_pos (norm_pos_iff.mpr hx)
    obtain ⟨t, ht, hm, ha⟩ := hf.2 U hU
    have hne : A i t x ≠ 0 := NormalizedAverage.integral_smul_ne_zero (f t) (fun g => σ i g x) x hx
      (orbit_integrable μ (σ i) (hcont i) (f t) x)
      ((f t).continuous.integrable_of_hasCompactSupport (f t).hasCompactSupport) hm ha
      (fun g hg => le_of_lt (ht hg))
    rw [hz] at hne
    exact hne rfl
  · intro a t
    obtain ⟨s, he⟩ := hf.1 a t
    refine ⟨s, fun i => ContinuousLinearMap.ext fun x => ?_⟩
    change (∫ g, f s g • σ i g x ∂μ) = σ i a (A i t x)
    simp_rw [he]
    exact (integratedActionLeftTranslation G (H i) μ (σ i) (hσ i)
      (fun y => (hcont i y).aestronglyMeasurable) (f t)
      ((f t).continuous.integrable_of_hasCompactSupport (f t).hasCompactSupport) x a).2.symm
  · intro i j B hB t
    refine ContinuousLinearMap.ext fun x => ?_
    change B (∫ g, f t g • σ i g x ∂μ) = ∫ g, f t g • σ j g (B x) ∂μ
    rw [← B.integral_comp_comm (orbit_integrable μ (σ i) (hcont i) (f t) x)]
    exact integral_congr_ae (ae_of_all _ fun g => by simp only [map_smul, hB])
  · intro i t
    exact hilbertSchmidtProductTraceClass _ _ _ _ (hs i t) (isHilbertSchmidt_adjoint _ (hs i t))

end Langlands.KazhdanPatterson
