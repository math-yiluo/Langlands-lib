import Langlands.Analysis.CompactProjectionConvolution

/-! # Finite-rank convolution fixing a compact-finite function -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.Analysis

variable {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (μ : Measure K) [IsFiniteMeasure μ]

omit [CompleteSpace E] in
private theorem integrable_compactLeftConvolution (ψ : C(K, ℂ)) (f : C(K, E)) :
    Integrable (fun k => ψ k • compactLeftTranslate k⁻¹ f) μ :=
  (ψ.continuous.smul (continuous_compactLeftTranslate.comp
    (continuous_inv.prodMk continuous_const))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [CompleteSpace E] in
private theorem integrable_compactLeftConvolution_evaluation
    (ψ : C(K, ℂ)) (f : C(K, E)) (k : K) :
    Integrable (fun x => ψ x • f (x⁻¹ * k)) μ :=
  (ψ.continuous.smul (f.continuous.comp
    (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private abbrev leftTranslateCLM (k : K) : C(K, E) →L[ℂ] C(K, E) :=
  ContinuousMap.compCLM ℂ E ⟨fun x => k * x, continuous_const.mul continuous_id⟩

/-- Left convolution by a continuous scalar weight on the compact group. -/
def compactLeftConvolution (ψ : C(K, ℂ)) : C(K, E) →L[ℂ] C(K, E) :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ k, ψ k • compactLeftTranslate k⁻¹ f ∂μ
      map_add' := fun f g => by
        change (∫ k, ψ k • leftTranslateCLM k⁻¹ (f + g) ∂μ) = _
        simp only [map_add, smul_add]
        exact integral_add (integrable_compactLeftConvolution μ ψ f)
          (integrable_compactLeftConvolution μ ψ g)
      map_smul' := fun c f => by
        change (∫ k, ψ k • leftTranslateCLM k⁻¹ (c • f) ∂μ) =
          c • ∫ k, ψ k • leftTranslateCLM k⁻¹ f ∂μ
        simp only [map_smul, smul_comm (ψ _) c, integral_smul] }
    ((∫ k, ‖ψ k‖ ∂μ) : ℝ) fun f => by
      change ‖∫ k, ψ k • compactLeftTranslate k⁻¹ f ∂μ‖ ≤ (∫ k, ‖ψ k‖ ∂μ) * ‖f‖
      rw [← integral_mul_const]
      apply norm_integral_le_of_norm_le
        ((ψ.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      filter_upwards with k
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => f.norm_coe_le_norm _

@[simp] theorem compactLeftConvolution_apply (ψ : C(K, ℂ)) (f : C(K, E)) (k : K) :
    compactLeftConvolution μ ψ f k = ∫ x, ψ x • f (x⁻¹ * k) ∂μ :=
  ((ContinuousMap.evalCLM ℂ k).integral_comp_comm
    (integrable_compactLeftConvolution μ ψ f)).symm.trans (by simp)

/-- Compact left convolution as a bounded bilinear map in the weight and input. -/
def compactLeftConvolutionCLM : C(K, ℂ) →L[ℂ] C(K, E) →L[ℂ] C(K, E) := by
  let T : C(K, ℂ) →ₗ[ℂ] C(K, E) →L[ℂ] C(K, E) :=
    { toFun := compactLeftConvolution μ
      map_add' := fun ψ χ => by
        ext f k
        change compactLeftConvolution μ (ψ + χ) f k =
          compactLeftConvolution μ ψ f k + compactLeftConvolution μ χ f k
        simp only [compactLeftConvolution_apply]
        change (∫ x, (ψ x + χ x) • f (x⁻¹ * k) ∂μ) =
          (∫ x, ψ x • f (x⁻¹ * k) ∂μ) + ∫ x, χ x • f (x⁻¹ * k) ∂μ
        simp only [add_smul]
        exact integral_add (integrable_compactLeftConvolution_evaluation μ ψ f k)
          (integrable_compactLeftConvolution_evaluation μ χ f k)
      map_smul' := fun c ψ => by
        ext f k
        change compactLeftConvolution μ (c • ψ) f k = c • compactLeftConvolution μ ψ f k
        simp only [compactLeftConvolution_apply]
        change (∫ x, (c * ψ x) • f (x⁻¹ * k) ∂μ) = c • ∫ x, ψ x • f (x⁻¹ * k) ∂μ
        simp only [mul_smul, integral_smul] }
  refine T.mkContinuous (μ.real Set.univ) fun ψ => ?_
  change ‖compactLeftConvolution (E := E) μ ψ‖ ≤ μ.real Set.univ * ‖ψ‖
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro k
  rw [compactLeftConvolution_apply]
  calc
    _ ≤ (‖ψ‖ * ‖f‖) * μ.real Set.univ := by
      apply norm_integral_le_of_norm_le_const
      exact Filter.Eventually.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul (ψ.norm_coe_le_norm _) (f.norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

@[simp] theorem compactLeftConvolutionCLM_apply (ψ : C(K, ℂ)) (f : C(K, E)) :
    compactLeftConvolutionCLM μ ψ f = compactLeftConvolution μ ψ f := rfl

/-- Left convolution preserves right covariance with respect to a continuous
linear operator on the coefficients. -/
theorem compactLeftConvolution_covariant (ψ : C(K, ℂ)) (f : C(K, E))
    (m : K) (A : E →L[ℂ] E) (hf : ∀ k, f (k * m) = A (f k)) (k : K) :
    compactLeftConvolution μ ψ f (k * m) = A (compactLeftConvolution μ ψ f k) := by
  rw [compactLeftConvolution_apply, compactLeftConvolution_apply,
    ← A.integral_comp_comm (integrable_compactLeftConvolution_evaluation μ ψ f k)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    change ψ x • f (x⁻¹ * (k * m)) = A (ψ x • f (x⁻¹ * k))
    rw [← mul_assoc, hf, map_smul])

omit [CompleteSpace E] in
private def leftTranslateOrbit (s : C(K, E)) : Submodule ℂ C(K, E) :=
  Submodule.span ℂ (Set.range fun k : K => compactLeftTranslate k s)

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [CompleteSpace E] in
private theorem leftTranslate_mem_leftTranslateOrbit (s : C(K, E)) (k : K)
    {f : C(K, E)} (hf : f ∈ leftTranslateOrbit s) :
    compactLeftTranslate k f ∈ leftTranslateOrbit s := by
  have h : leftTranslateOrbit s ≤ (leftTranslateOrbit s).comap
      (leftTranslateCLM k).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    change compactLeftTranslate k (compactLeftTranslate a s) ∈ leftTranslateOrbit s
    have he : compactLeftTranslate k (compactLeftTranslate a s) =
        compactLeftTranslate (a * k) s := by
      ext x
      simp [mul_assoc]
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self _)
  exact h hf

omit [CompleteSpace E] in
private def leftOrbitCoefficient (s : C(K, E)) [FiniteDimensional ℂ (leftTranslateOrbit s)] :
    Module.Dual ℂ (leftTranslateOrbit s) →ₗ[ℂ] C(K, ℂ) where
  toFun ℓ :=
    ⟨fun k => ℓ ⟨compactLeftTranslate k s, Submodule.subset_span (Set.mem_range_self k)⟩,
      ℓ.toContinuousLinearMap.continuous.comp
        ((continuous_compactLeftTranslate.comp (continuous_id.prodMk continuous_const)).subtype_mk _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [MeasurableSpace K] [BorelSpace K] [CompleteSpace E] in
private theorem leftOrbitCoefficient_rightTranslate (s : C(K, E))
    [FiniteDimensional ℂ (leftTranslateOrbit s)] (k : K)
    (f : (leftOrbitCoefficient s).range) :
    compactRightTranslate k f.val ∈ (leftOrbitCoefficient s).range := by
  obtain ⟨ℓ, hℓ⟩ := f.property
  let A : leftTranslateOrbit s →ₗ[ℂ] leftTranslateOrbit s :=
    ((leftTranslateCLM k).toLinearMap.comp (leftTranslateOrbit s).subtype).codRestrict
      (leftTranslateOrbit s) fun w => leftTranslate_mem_leftTranslateOrbit s k w.property
  refine ⟨ℓ.comp A, ?_⟩
  rw [← hℓ]
  ext x
  change ℓ _ = ℓ _
  congr 1
  apply Subtype.ext
  ext y
  change s (x * (k * y)) = s ((x * k) * y)
  rw [mul_assoc]

variable [IsOpenPosMeasure μ] [IsMulRightInvariant μ] [IsInvInvariant μ] [FiniteDimensional ℂ E]

/-- A continuous function with finite-dimensional left translation span is
fixed by a finite-rank idempotent given by left convolution. -/
theorem exists_compactLeftConvolution_projection (s : C(K, E))
    (hs : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : K => fun x => s (k⁻¹ * x)))) :
    ∃ ψ : C(K, ℂ), compactLeftConvolution μ ψ s = s ∧
      (∀ f : C(K, E), compactLeftConvolution μ ψ (compactLeftConvolution μ ψ f) =
        compactLeftConvolution μ ψ f) ∧
      FiniteDimensional ℂ (compactLeftConvolution (E := E) μ ψ).toLinearMap.range := by
  let O := leftTranslateOrbit s
  let S := Submodule.span ℂ (Set.range fun k : K => fun x => s (k⁻¹ * x))
  let : FiniteDimensional ℂ S := hs
  let forget := ContinuousMap.coeFnLinearMap ℂ (α := K) (M := E)
  have hO : O ≤ S.comap forget := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span ⟨k⁻¹, ?_⟩
    change (fun x => s (k⁻¹⁻¹ * x)) = fun x => s (k * x)
    simp only [inv_inv]
  let j : O →ₗ[ℂ] S := (forget.comp O.subtype).codRestrict S fun u => hO u.property
  let : FiniteDimensional ℂ (leftTranslateOrbit s) := FiniteDimensional.of_injective j
    (fun u v h => Subtype.ext (ContinuousMap.ext fun k =>
      congrArg (fun z : S => z.val k) h))
  let W := (leftOrbitCoefficient s).range
  obtain ⟨ψ, hψ⟩ := exists_weight_eq_compactL2Projection μ W
    (leftOrbitCoefficient_rightTranslate s)
  let P : C(K, E) →L[ℂ] C(K, E) := compactLeftConvolution μ ψ
  let b := Module.finBasis ℂ E
  let L (i : Fin (Module.finrank ℂ E)) := (b.coord i).toContinuousLinearMap
  let T (i : Fin (Module.finrank ℂ E)) := ContinuousLinearMap.compLeftContinuous ℂ K (L i)
  have hcoord (i) (f : C(K, E)) : T i (P f) = (compactL2Projection μ W (T i f)).val := by
    ext k
    change L i (compactLeftConvolution μ ψ f k) = (compactL2Projection μ W (T i f)).val k
    rw [compactLeftConvolution_apply, hψ]
    rw [← (L i).integral_comp_comm (integrable_compactLeftConvolution_evaluation μ ψ f k)]
    apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact (L i).map_smul (ψ x) (f (x⁻¹ * k))
  have hsep (f g : C(K, E)) (h : ∀ i, T i f = T i g) : f = g := by
    ext k
    apply b.equivFun.injective
    funext i
    exact congrArg (fun u : C(K, ℂ) => u k) (h i)
  have hfixed (f : C(K, E)) (hf : ∀ i, T i f ∈ W) : P f = f := by
    apply hsep
    intro i
    rw [hcoord]
    exact congrArg Subtype.val (compactL2Projection_subtype μ W ⟨T i f, hf i⟩)
  have hmem (f : C(K, E)) (i) : T i (P f) ∈ W := by
    rw [hcoord]
    exact (compactL2Projection μ W (T i f)).property
  refine ⟨ψ, hfixed s ?_, fun f => hfixed (P f) (hmem f), ?_⟩
  · intro i
    let ℓ : Module.Dual ℂ O := (L i).toLinearMap.comp
      ((ContinuousMap.evalCLM ℂ 1).toLinearMap.comp O.subtype)
    refine ⟨ℓ, ?_⟩
    ext k
    change L i (s (k * 1)) = L i (s k)
    rw [mul_one]
  · have hm (i) (f : P.toLinearMap.range) : T i f.val ∈ W := by
      obtain ⟨g, hg⟩ := f.property
      exact hg ▸ hmem g i
    let J : P.toLinearMap.range →ₗ[ℂ] (Fin (Module.finrank ℂ E) → W) :=
      LinearMap.pi fun i => ((T i).toLinearMap.comp P.toLinearMap.range.subtype).codRestrict
        W (hm i)
    exact FiniteDimensional.of_injective J fun f g h =>
      Subtype.ext (hsep f.val g.val fun i => congrArg (fun z => (z i : W).val) h)

end Langlands.Analysis
