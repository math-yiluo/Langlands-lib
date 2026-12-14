import Langlands.Covering.KazhdanPatterson.KPPositiveOccurrenceTraceStatement
import Langlands.Analysis.TraceClassIdealProof
import Langlands.Representation.Archimedean.HilbertIntertwinerEvaluation
import Langlands.Representation.Archimedean.UnitaryCommutant

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped InnerProductSpace ContDiff Manifold

attribute [local irreducible] IsTraceClass leftModulus operatorTrace

namespace PositiveOccurrence

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] {J : ModelWithCorners ℝ E M}
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace M G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
  {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {σ : G →* (V →L[ℂ] V)} {τ : G →* (W →L[ℂ] W)}
  (hσ : IsContinuousRepresentation σ) (hτ : IsContinuousRepresentation τ)
  (uσ : ∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ)
  (uτ : ∀ g x y, ⟪τ g x, τ g y⟫_ℂ = ⟪x, y⟫_ℂ)

private theorem integrated (j : W →L[ℂ] V) (hj : ∀ g w, j (τ g w) = σ g (j w))
    (t : ManifoldTestFunction J G) :
    j ∘L integratedManifoldTestAction J τ hτ μ t =
      integratedManifoldTestAction J σ hσ μ t ∘L j := by
  ext1 w
  have h : Continuous (fun g => τ g w) := hτ.comp (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun g => (t : G → ℂ) g • τ g w) μ :=
    (t.contMDiff.continuous.smul h).integrable_of_hasCompactSupport t.hasCompactSupport.smul_right
  simp only [ContinuousLinearMap.comp_apply, integratedManifoldTestAction_apply]
  rw [← j.integral_comp_comm hi]
  simp only [map_smul, hj]

include uσ uτ in
theorem positive (j : W →L[ℂ] V) (hj : ∀ g w, j (τ g w) = σ g (j w))
    (t : ManifoldTestFunction J G) :
    let A := integratedManifoldTestAction J σ hσ μ t
    let B := integratedManifoldTestAction J τ hτ μ t
    (A.adjoint ∘L A) ∘L j = j ∘L (B.adjoint ∘L B) := by
  have ha := integrated μ hσ hτ j hj t
  have hd := integrated μ hτ hσ j.adjoint
    (fun g v => adjoint_mem_boundedIntertwiners τ σ uτ uσ ⟨j, hj⟩ g v) t
  apply_fun ContinuousLinearMap.adjoint at hd
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at hd
  dsimp only
  rw [ContinuousLinearMap.comp_assoc, ← ha, ← ContinuousLinearMap.comp_assoc, hd,
    ContinuousLinearMap.comp_assoc]

omit [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] in
include uσ uτ in
private theorem restrict_trace (hi : IsTopologicallyIrreducible τ)
    (T : W →L[ℂ] V) (ht : T ≠ 0) (he : ∀ g w, T (τ g w) = σ g (T w))
    (Z : V →L[ℂ] V) (j : W →L[ℂ] V) (Y : W →L[ℂ] W)
    (h : Z ∘L j = T ∘L Y) (hz : IsTraceClass Z) : IsTraceClass Y := by
  have hadj (g : G) (v : V) : T.adjoint (σ g v) = τ g (T.adjoint v) :=
    adjoint_mem_boundedIntertwiners τ σ uτ uσ ⟨T, he⟩ g v
  obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute τ uτ hi (T.adjoint ∘L T)
    (fun g => ContinuousLinearMap.ext fun w => by
      change T.adjoint (T (τ g w)) = τ g (T.adjoint (T w))
      rw [he, hadj])
  have hn : c ≠ 0 := by
    intro h0
    have ht' := T.norm_adjoint_comp_self
    rw [hc, h0, zero_smul, norm_zero] at ht'
    exact ht (norm_eq_zero.mp (mul_self_eq_zero.mp ht'.symm))
  have hs := isTraceClass_sandwich Z T.adjoint j hz
  rw [ContinuousLinearMap.comp_assoc, h, ← ContinuousLinearMap.comp_assoc, hc,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] at hs
  simpa only [inv_smul_smul₀ hn] using isTraceClass_smul c⁻¹ _ hs

end PositiveOccurrence

open PositiveOccurrence

/-- The positive test on an irreducible occurrence inherits trace class from
any separating family of equivariant tests on the ambient space. -/
theorem kpPositiveOccurrenceTrace : KPPositiveOccurrenceTraceStatement := by
  intro E _ _ M _ J G _ _ _ _ _ μ _ V W _ _ _ _ _ _ σ τ hσ hτ uσ uτ hi j hn hj t A B X Y
  have hxy : X ∘L j = j ∘L Y := positive μ hσ hτ uσ uτ j hj t
  refine ⟨fun D hd => ?_, hxy, ?_⟩
  · exact positive μ hσ hσ uσ uσ D (fun g v => DFunLike.congr_fun (hd g).eq v) t
  intro hs
  obtain ⟨w, hw⟩ : ∃ w, j w ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  obtain ⟨D, hd, hw', hz⟩ := hs (j w) hw
  refine restrict_trace uσ uτ hi (D ∘L j) (fun h => hw' (DFunLike.congr_fun h w))
    (fun g v => ?_) (D ∘L X) j Y ?_ hz
  · simp only [ContinuousLinearMap.comp_apply, hj]
    exact DFunLike.congr_fun (hd g).eq (j v)
  · rw [ContinuousLinearMap.comp_assoc, hxy, ContinuousLinearMap.comp_assoc]

end Langlands.KazhdanPatterson
