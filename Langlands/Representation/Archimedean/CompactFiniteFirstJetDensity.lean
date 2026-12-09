import Langlands.Geometry.Manifold.GroupAdjointDifferential
import Langlands.Representation.Archimedean.CompactRepresentativeWeightDensity
import Langlands.Representation.Archimedean.CompactSmoothApproximation
import Langlands.Representation.Archimedean.HarishChandraCompactFiniteSmoothVectors
import Langlands.Representation.Archimedean.HarishChandraIntegratedEnvelopingAction

/-! # Compact-finite approximation in the first Lie derivative -/

noncomputable section

open Filter Function Langlands.Analysis Langlands.CompactRepresentativeWeights
  Langlands.Geometry.Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

set_option autoImplicit false

namespace Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  [CompactSpace K] (π : IrreducibleUnitaryHilbertRepresentation G K)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
set_option backward.isDefEq.respectTransparency false in
private theorem continuous_groupTangentConjugation :
    Continuous (fun g : G ↦ (show E →L[ℝ] E from groupTangentConjugation I g)) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let c := extChartAt I (1 : G)
  let A (g : G) : E →L[ℝ] E := groupTangentConjugation I g
  have h₀ : ContinuousAt A 1 := by
    have h := (hasFDerivAt_groupTangentConjugation_in_chart (G := G) I).continuousAt.comp
      (continuousAt_extChartAt (I := I) (1 : G))
    apply h.congr
    filter_upwards [extChartAt_source_mem_nhds (I := I) (1 : G)] with g hg
    change A (c.symm (c g)) = A g
    rw [c.left_inv hg]
  apply continuous_iff_continuousAt.mpr
  intro g
  have h : ContinuousAt (fun x : G ↦ (A g).comp (A (g⁻¹ * x))) g :=
    ((ContinuousLinearMap.compL ℝ E E E (A g)).continuous.continuousAt).comp
      (h₀.comp_of_eq ((continuous_const.mul continuous_id).continuousAt)
        (inv_mul_cancel g))
  convert h using 1
  funext x
  rw [← groupTangentConjugation_mul I g (g⁻¹ * x), mul_inv_cancel_left]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace ↥K] in
set_option backward.isDefEq.respectTransparency false in
/-- The derivative of a smooth orbit along an integral curve of a
left-invariant field is the translate of the derived Lie algebra action. -/
theorem hasDerivAt_orbit_integralCurve (X : 𝔤) {γ : ℝ → G}
    (hγ : IsMIntegralCurve γ (mulInvariantVectorField X)) {v : π.Space}
    (hv : IsSmoothVector I π.action v) (t : ℝ) :
    HasDerivAt (fun s ↦ π.action (γ s) v)
      (π.action (γ t) (lieDerivative I π.action X v)) t := by
  let f := orbitMap π.action v
  have hf : MDifferentiableAt I 𝓘(ℝ, π.Space) f (γ t) := hv.mdifferentiableAt (by simp)
  have hl' : ContMDiff I I ∞ (fun g : G ↦ γ t * g) := contMDiff_const.mul contMDiff_id
  have hl : MDifferentiableAt I I (fun g : G ↦ γ t * g) 1 := hl'.mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt I 𝓘(ℝ, π.Space) f ((fun g : G ↦ γ t * g) 1) := by
    simpa only [mul_one] using hf
  have h := (hf.hasMFDerivAt.comp t (hγ t)).hasFDerivAt.hasDerivAt
  have he := apply_lieDerivative I π.action (γ t) X hv
  change _ = mfderiv I 𝓘(ℝ, π.Space) (f ∘ fun g : G ↦ γ t * g) 1 X at he
  rw [mfderiv_comp 1 hf' hl, mul_one] at he
  change _ = mfderiv I 𝓘(ℝ, π.Space) f (γ t) (mulInvariantVectorField X (γ t)) at he
  apply HasDerivAt.congr_deriv h
  refine Eq.trans ?_ he.symm
  change mfderiv I 𝓘(ℝ, π.Space) f (γ t)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (γ t))) 1) = _
  rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]

variable (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure G) [μ.IsHaarMeasure]

local notation "j" => (ContinuousMap.mk Subtype.val continuous_subtype_val : C(K, G))

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace ↥K] in
set_option backward.isDefEq.respectTransparency false in
private theorem continuous_lieDerivative_compactOrbit (X : 𝔤) (v : smoothVectors I π.action) :
    Continuous (fun k : K ↦ lieDerivative I π.action X (π.action (k : G) v)) := by
  have hco : Continuous (fun k : K ↦ SmoothAction.conjugateDirection I (k : G) X) := by
    let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    have hInv : Continuous (fun k : K ↦ (k : G)⁻¹) := continuous_subtype_val.inv
    have h := ((continuous_groupTangentConjugation (G := G) I).comp hInv).clm_apply
      (continuous_const (y := X))
    change Continuous (fun k : K ↦ (groupTangentConjugation I (k : G)⁻¹ : E →L[ℝ] E) X) at h
    have he (k : K) :
        SmoothAction.conjugateDirection I (k : G) = groupTangentConjugation I (k : G)⁻¹ := by
      unfold SmoothAction.conjugateDirection groupTangentConjugation
      rw [inv_inv]
    simp_rw [he]
    exact h
  simp_rw [SmoothAction.lieDerivative_apply I π.action _ X v.property]
  exact π.continuous_action.comp (continuous_subtype_val.prodMk
    (((mfderiv I 𝓘(ℝ, π.Space) (orbitMap π.action v) 1).continuous).comp hco))

omit [T2Space G] [SecondCountableTopology G] in
include ν in
private theorem isFiniteVector_compactWeightedOrbit_of_finiteWeights [IsTopologicalGroup G] (v : π.Space)
    {a : C(K, ℂ)} (ha : a ∈ finiteWeights (K := K)) :
    FiniteVectors.IsFiniteVector π.restrictToCompact
      (compactWeightedOrbit ν π.action π.continuous_action j a v) := by
  let F : C(K, ℂ) →ₗ[ℂ] π.Space :=
    (compactWeightedIntegral ν
      (⟨fun k ↦ π.action (k : G) v,
        π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)⟩ : C(K, π.Space))).toLinearMap
  let T : (leftRegular (K := K)).IntertwiningMap π.restrictToCompact :=
    { toLinearMap := F
      isIntertwining' := fun k ↦ by
        apply LinearMap.ext
        intro a
        change (∫ x, a (k⁻¹ * x) • π.action (x : G) v ∂ν) =
          π.action (k : G) (∫ x, a x • π.action (x : G) v ∂ν)
        have hi : Integrable (fun x : K ↦ a x • π.action (x : G) v) ν :=
          integrable_compactWeightedOrbit ν π.action π.continuous_action j a v
        rw [← (π.action (k : G)).integral_comp_comm hi]
        rw [← integral_mul_left_eq_self (μ := ν) (fun x : K ↦
          a (k⁻¹ * x) • π.action (x : G) v) k]
        simp only [inv_mul_cancel_left, Subgroup.coe_mul, map_smul, map_mul, mul_apply_eq_comp] }
  exact (show FiniteVectors.IsFiniteVector leftRegular a from ha).map T

omit [SecondCountableTopology G] in
include ν in
private theorem lieDerivative_compactWeightedOrbit (X : 𝔤) (v : smoothVectors I π.action)
    (a : C(K, ℂ)) (hs : IsSmoothVector I π.action
      (compactWeightedOrbit ν π.action π.continuous_action j a v)) :
    lieDerivative I π.action X (compactWeightedOrbit ν π.action π.continuous_action j a v) =
      ∫ k, a k • lieDerivative I π.action X (π.action (k : G) v) ∂ν := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨γ, h0, _, hγ, _⟩ := exists_oneParameterSubgroup_isMIntegralCurve X
  let T := compactWeightedOrbit ν π.action π.continuous_action j a v
  let F (t : ℝ) (k : K) := a k • π.action (γ t) (π.action (k : G) v)
  let D (k : K) := a k • lieDerivative I π.action X (π.action (k : G) v)
  let F' (t : ℝ) (k : K) := π.action (γ t) (D k)
  have hD : Continuous D := a.continuous.smul (π.continuous_lieDerivative_compactOrbit I X v)
  have hF (t : ℝ) : Continuous (F t) := a.continuous.smul
    ((π.action (γ t)).continuous.comp (π.continuous_action.comp
      (continuous_subtype_val.prodMk continuous_const)))
  have hF' (t : ℝ) : Continuous (F' t) := (π.action (γ t)).continuous.comp hD
  have hFdiff (k : K) (t : ℝ) : HasDerivAt (fun s ↦ F s k) (F' t k) t := by
    convert (π.hasDerivAt_orbit_integralCurve I X hγ
        (isSmoothVector_apply I π.action v.property (k : G)) t).const_smul (a k) using 1
    simp only [F', D, map_smul]
  have hi (t : ℝ) : Integrable (F t) ν :=
    (hF t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDi : Integrable (fun k ↦ ‖D k‖) ν :=
    hD.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm (t : ℝ) (k : K) : ‖F' t k‖ = ‖D k‖ := by
    change ‖π.action (γ t) (D k)‖ = _
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), π.unitary, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := F) (F' := F') (s := univ) (x₀ := 0) univ_mem
    (Eventually.of_forall fun t ↦ (hi t).aestronglyMeasurable) (hi 0)
    ((hF' 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
    (ae_of_all _ fun k t _ ↦ (hnorm t k).le) hDi (ae_of_all _ fun k t _ ↦ hFdiff k t)).2
  have he : (fun t ↦ ∫ k, F t k ∂ν) = fun t ↦ π.action (γ t) T := by
    funext t
    change (∫ k, F t k ∂ν) = π.action (γ t) (∫ k, a k • π.action (k : G) v ∂ν)
    have hi' : Integrable (fun k : K ↦ a k • π.action (k : G) v) ν :=
      integrable_compactWeightedOrbit ν π.action π.continuous_action j a v
    rw [← (π.action (γ t)).integral_comp_comm hi']
    simp only [F, map_smul]
  have hd := π.hasDerivAt_orbit_integralCurve I X hγ hs 0
  rw [he] at h
  have hcomp := hd.unique h
  simpa only [h0, map_one, one_apply_eq_self, F', D] using hcomp

/-- Approximate a smooth vector and one of its Lie derivatives simultaneously
by the corresponding pair for compact-finite smooth vectors. -/
def IsCompactFiniteFirstJetDense (X : 𝔤) : Prop :=
  ∀ v : smoothVectors I π.action,
    ((v : π.Space), lieDerivative I π.action X v) ∈ closure
      (range fun w : π.compactFiniteSmoothPart I ↦
        ((w.val : π.Space), lieDerivative I π.action X w.val))

include ν μ in
theorem isCompactFiniteFirstJetDense (X : 𝔤) : π.IsCompactFiniteFirstJetDense I X := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  intro v
  let Z : C(K, π.Space × π.Space) :=
    ⟨fun k ↦ (π.action (k : G) v, lieDerivative I π.action X (π.action (k : G) v)),
      (π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)).prodMk
        (π.continuous_lieDerivative_compactOrbit I X v)⟩
  let W := compactWeightedIntegral ν Z
  have hZ : Z 1 = ((v : π.Space), lieDerivative I π.action X v) := by simp [Z]
  have hclose : Z 1 ∈ closure (range W) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let U : Set K := {k | ‖Z k - Z 1‖ < ε / 2}
    have hU : U ∈ 𝓝 (1 : K) :=
      (Z.continuous.sub continuous_const).norm.continuousAt
        (gt_mem_nhds (by simpa using half_pos hε))
    obtain ⟨a, haU, ha, hn⟩ := CompactSmoothAverage.exists_normalized_weight ν 1 hU
    refine ⟨W a, mem_range_self a, ?_⟩
    rw [dist_comm, dist_eq_norm, compactWeightedIntegral_apply]
    exact (CompactSmoothAverage.norm_integral_average_sub_le_of_support ν a Z (Z 1) ha hn
      (fun k hk ↦ (haU k hk).le)).trans_lt (half_lt_self hε)
  rw [← hZ]
  refine (closure_minimal (s := range W) ?_ isClosed_closure) hclose
  rintro _ ⟨a, rfl⟩
  have hdense := dense_finiteWeights_of_compactGroup ν
  have hmem := mem_closure_image W.continuous.continuousAt (hdense a)
  refine closure_mono ?_ hmem
  rintro _ ⟨b, hb, rfl⟩
  let w := compactWeightedOrbit ν π.action π.continuous_action j b v
  have hw := π.isFiniteVector_compactWeightedOrbit_of_finiteWeights ν v hb
  have hs := π.isSmoothVector_of_compactFinite I ν μ hw
  refine ⟨⟨⟨w, hs⟩, hw⟩, Prod.ext ?_ ?_⟩
  · change w = ContinuousLinearMap.fst ℂ π.Space π.Space (W b)
    rw [compactWeightedIntegral_apply, ← (ContinuousLinearMap.fst ℂ π.Space π.Space).integral_comp_comm
      (compactWeightedIntegral_integrable ν Z b)]
    rfl
  · change lieDerivative I π.action X w = ContinuousLinearMap.snd ℂ π.Space π.Space (W b)
    rw [compactWeightedIntegral_apply,
      ← (ContinuousLinearMap.snd ℂ π.Space π.Space).integral_comp_comm
        (compactWeightedIntegral_integrable ν Z b)]
    exact π.lieDerivative_compactWeightedOrbit I ν X v b hs

end Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation
