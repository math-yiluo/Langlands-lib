import Langlands.Geometry.Manifold.BoundarylessOneParameterSubgroup
import Langlands.Representation.Archimedean.HarishChandraCompactFiniteTestTrace
import Langlands.Representation.Archimedean.HarishChandraIntegratedSmoothVectors
import Langlands.Representation.Archimedean.ManifoldSmoothVectorEnvelopingAction
import Langlands.Representation.Archimedean.ManifoldTestEnvelopingAction
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Compatibility of integration with the two enveloping algebra actions -/

noncomputable section

open Filter Function Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Geometry.Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Pointwise TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (π : G →* (V →L[ℂ] V)) (hπ : IsContinuousRepresentation π)
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] 𝔤)

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem hasDerivAt_leftTranslatedTest (X : 𝔤) (f : ManifoldTestFunction I G)
    {γ : ℝ → G} (hγ : IsMIntegralCurve γ (mulInvariantVectorField X)) (t : ℝ) (x : G) :
    HasDerivAt (fun r => (f : G → ℂ) ((γ r)⁻¹ * x))
      (leftRegularDirectionalValue I X f ((γ t)⁻¹ * x)) t := by
  let k := (f : G → ℂ) ∘ Inv.inv
  have hk : ContMDiff I 𝓘(ℝ, ℂ) ∞ k := f.contMDiff.comp (contMDiff_inv I ∞)
  have horbit : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y : G => k (x⁻¹ * y)) :=
    hk.comp (contMDiff_const.mul contMDiff_id)
  have h := ((horbit.mdifferentiableAt (by simp)).hasMFDerivAt.comp t (hγ t)).hasFDerivAt.hasDerivAt
  have h' : HasDerivAt (fun r => k (x⁻¹ * γ r))
      (mvfderiv I (fun y : G => k (x⁻¹ * y)) (γ t) (mulInvariantVectorField X (γ t))) t := by
    change HasDerivAt (fun r => k (x⁻¹ * γ r))
      (mvfderiv I (fun y : G => k (x⁻¹ * y)) (γ t)
        (((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (γ t))) 1)) t at h
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using h
  rw [← groupDirectionalValue_eq_invariant I X horbit, groupDirectionalValue_leftTranslation] at h'
  simpa only [leftRegularDirectionalValue, k, comp_apply, mul_inv_rev, inv_inv] using h'

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [SecondCountableTopology G] [LieGroup I ∞ G]
  [MeasurableSpace G] [BorelSpace G] [CompleteSpace V] in
private theorem hasDerivAt_representation_curve (X : 𝔤) {w : V}
    (hw : IsSmoothVector I π w) {γ : ℝ → G} (h0 : γ 0 = 1)
    (hγ : IsMIntegralCurve γ (mulInvariantVectorField X)) :
    HasDerivAt (fun t => π (γ t) w) (lieDerivative I π X w) 0 := by
  let F := orbitMap π w
  have h := ((hw.mdifferentiableAt (x := γ 0) (by simp)).hasMFDerivAt.comp 0
    (hγ 0)).hasFDerivAt.hasDerivAt
  have hfield : mulInvariantVectorField X (1 : G) = X := by
    have hleft : (fun x : G => 1 * x) = id := funext one_mul
    change mfderiv I I (fun x : G => 1 * x) 1 X = X
    rw [hleft, mfderiv_id]
    rfl
  have hEq : mfderiv I 𝓘(ℝ, V) F (γ 0)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (γ 0))) 1) =
        lieDerivative I π X w := by
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    let F' : G → V := fun g => mfderiv I 𝓘(ℝ, V) F g (mulInvariantVectorField X g)
    change F' (γ 0) = _
    rw [h0]
    change mfderiv I 𝓘(ℝ, V) F 1 (mulInvariantVectorField X 1) = _
    rw [hfield]
    rfl
  change HasDerivAt (fun t => π (γ t) w) _ 0 at h
  exact h.congr_deriv hEq

/-- Differentiating a test by the left regular action differentiates the
smooth output of its integrated action. -/
theorem integratedManifoldTestAction_leftRegularTestDerivative (X : 𝔤)
    (f : ManifoldTestFunction I G) (v : V) :
    integratedManifoldTestAction I π hπ μ (leftRegularTestDerivative I X f) v =
      lieDerivative I π X (integratedManifoldTestAction I π hπ μ f v) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨γ, h0, _, hγ, _⟩ := exists_oneParameterSubgroup_isMIntegralCurve X
  let w := integratedManifoldTestAction I π hπ μ f v
  let D := leftRegularDirectionalValue I X (f : G → ℂ)
  let Φ (t : ℝ) (x : G) := (f : G → ℂ) ((γ t)⁻¹ * x) • π x v
  let Φ' (t : ℝ) (x : G) := D ((γ t)⁻¹ * x) • π x v
  have hΦdiff (x : G) (t : ℝ) : HasDerivAt (fun r => Φ r x) (Φ' t x) t :=
    (hasDerivAt_leftTranslatedTest I X f hγ t x).smul_const (π x v)
  have hcont : Continuous (fun x : G => π x v) :=
    hπ.comp (continuous_id.prodMk continuous_const)
  have hΦc (t : ℝ) : Continuous (Φ t) :=
    (f.contMDiff.continuous.comp (continuous_const.mul continuous_id)).smul hcont
  have hD : Continuous D := (contMDiff_leftRegularDirectionalValue I X f.contMDiff).continuous
  have hΦ'c (t : ℝ) : Continuous (Φ' t) :=
    (hD.comp (continuous_const.mul continuous_id)).smul hcont
  have hΦ₀ : Φ 0 = fun x => (f : G → ℂ) x • π x v := by
    funext x
    simp only [Φ, h0, inv_one, one_mul]
  have hΦi : Integrable (Φ 0) μ := hΦ₀ ▸
    (f.contMDiff.continuous.smul hcont).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
  let S := (γ '' Metric.closedBall (0 : ℝ) 1) * tsupport (f : G → ℂ)
  have hSc : IsCompact S :=
    ((isCompact_closedBall _ _).image hγ.continuous).mul f.hasCompactSupport
  obtain ⟨B, hB⟩ := (f.hasCompactSupport.image hD).isBounded.exists_norm_le
  obtain ⟨Bv, hBv⟩ := (hSc.image hcont).isBounded.exists_norm_le
  let C := max B 0 * max Bv 0
  have hC : 0 ≤ C := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hbound (x : G) (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) 1) :
      ‖Φ' t x‖ ≤ S.indicator (fun _ => C) x := by
    by_cases hx : (γ t)⁻¹ * x ∈ tsupport (f : G → ℂ)
    · have hS : x ∈ S := mem_mul.mpr
        ⟨γ t, ⟨t, Metric.ball_subset_closedBall ht, rfl⟩, (γ t)⁻¹ * x, hx,
          mul_inv_cancel_left _ _⟩
      rw [indicator_of_mem hS]
      change ‖D ((γ t)⁻¹ * x) • π x v‖ ≤ C
      rw [norm_smul]
      exact mul_le_mul ((hB _ ⟨_, hx, rfl⟩).trans (le_max_left _ _))
        ((hBv _ ⟨x, hS, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    · have hz : D ((γ t)⁻¹ * x) = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (tsupport_leftRegularDirectionalValue_subset I X f h))
      change ‖D ((γ t)⁻¹ * x) • π x v‖ ≤ _
      rw [hz, zero_smul, norm_zero]
      exact indicator_nonneg (fun _ _ => hC) x
  have hCi : Integrable (S.indicator (fun _ => C)) μ :=
    (integrableOn_const hSc.measure_ne_top).integrable_indicator hSc.measurableSet
  have hI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := Φ) (F' := Φ')
    (bound := S.indicator (fun _ => C)) (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t => (hΦc t).aestronglyMeasurable) hΦi
    (hΦ'c 0).aestronglyMeasurable (ae_of_all _ hbound) hCi
    (ae_of_all _ fun x t _ => hΦdiff x t)).2
  have hEq : (fun t => ∫ x, Φ t x ∂μ) = fun t => π (γ t) w := by
    funext t
    exact DFunLike.congr_fun (integratedManifoldTestAction_leftTranslate I π hπ μ (γ t) f) v
  rw [hEq] at hI
  have hRep := hasDerivAt_representation_curve I π X (isSmoothVector_integratedManifoldTestAction I π hπ μ f v) h0 hγ
  have h := hI.unique hRep
  simpa only [Φ', h0, inv_one, one_mul, integratedManifoldTestAction_apply, leftRegularTestDerivative_apply, D]
    using h

/-- Integrating a test at a fixed vector as a linear map into the smooth vectors. -/
def smoothIntegratedManifoldTestActionLinear (v : V) :
    ManifoldTestFunction I G →ₗ[ℂ] smoothVectors I π where
  toFun f := smoothIntegratedManifoldTestAction I π hπ μ f v
  map_add' f q :=
    Subtype.ext (DFunLike.congr_fun (map_add (integratedManifoldTestAction I π hπ μ) f q) v)
  map_smul' c f :=
    Subtype.ext (DFunLike.congr_fun (map_smul (integratedManifoldTestAction I π hπ μ) c f) v)

/-- The integrated action intertwines the enveloping actions on tests and on smooth vectors. -/
theorem smoothIntegratedManifoldTestAction_enveloping_apply (z : 𝔘) (f : ManifoldTestFunction I G)
    (v : V) :
    smoothIntegratedManifoldTestAction I π hπ μ (leftRegularTestEnvelopingAction I z f) v =
      SmoothVectorManifold.envelopingAction I π z (smoothIntegratedManifoldTestAction I π hπ μ f v) := by
  induction z using Langlands.Archimedean.InfinitesimalCharacter.envInduction generalizing f with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact map_smul (smoothIntegratedManifoldTestActionLinear I π hπ μ v) c f
  | «ι» Z =>
    revert f
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      intro f
      rw [leftRegularTestEnvelopingAction_ι_tmul]
      have h := map_smul (smoothIntegratedManifoldTestActionLinear I π hπ μ v) c
        (leftRegularTestDerivative I X f)
      change smoothIntegratedManifoldTestAction I π hπ μ (c • leftRegularTestDerivative I X f) v =
        c • smoothIntegratedManifoldTestAction I π hπ μ (leftRegularTestDerivative I X f) v at h
      rw [h]
      apply Subtype.ext
      simp only [Submodule.coe_smul, coe_smoothIntegratedManifoldTestAction_apply,
        SmoothVectorManifold.envelopingAction_ι_tmul,
        integratedManifoldTestAction_leftRegularTestDerivative]
    | add Z W hZ hW =>
      intro f
      apply Subtype.ext
      simp only [map_add, LinearMap.add_apply, coe_smoothIntegratedManifoldTestAction_apply,
        Submodule.coe_add]
      exact congrArg₂ (· + ·) (congrArg Subtype.val (hZ f)) (congrArg Subtype.val (hW f))
  | mul Z W hZ hW =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hZ, hW]
  | add Z W hZ hW =>
    apply Subtype.ext
    simp only [map_add, LinearMap.add_apply, coe_smoothIntegratedManifoldTestAction_apply,
      Submodule.coe_add]
    exact congrArg₂ (· + ·) (congrArg Subtype.val (hZ f)) (congrArg Subtype.val (hW f))

end Langlands.Archimedean

namespace Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  (π : IrreducibleUnitaryHilbertRepresentation G K) (μ : Measure G) [μ.IsHaarMeasure]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] 𝔤)

/-- Differentiating a test by the left regular action differentiates the
smooth output of its integrated action. -/
theorem integratedAction_leftRegularTestDerivative (X : 𝔤)
    (f : ManifoldTestFunction I G) (v : π.Space) :
    π.integratedAction I μ (leftRegularTestDerivative I X f) v =
      lieDerivative I π.action X (π.integratedAction I μ f v) :=
  integratedManifoldTestAction_leftRegularTestDerivative I π.action π.continuous_action μ X f v

/-- The integrated action intertwines the enveloping actions on tests and on smooth vectors. -/
theorem smoothIntegratedAction_enveloping_apply (z : 𝔘) (f : ManifoldTestFunction I G)
    (v : π.Space) :
    π.smoothIntegratedAction I μ (leftRegularTestEnvelopingAction I z f) v =
      SmoothVectorManifold.envelopingAction I π.action z (π.smoothIntegratedAction I μ f v) :=
  smoothIntegratedManifoldTestAction_enveloping_apply I π.action π.continuous_action μ z f v

/-- On trace-class tests, the trace has the scalar eigenvalue of any
adjoint-invariant enveloping algebra element. -/
theorem exists_operatorTrace_enveloping_eigenvalue
    (hTrace : ∀ f, IsTraceClass (π.integratedAction I μ f)) (z : 𝔘)
    (hz : ∀ g : G, ∃ φ : 𝔘 →ₐ[ℂ] 𝔘,
      (∀ (c : ℂ) (X : 𝔤), φ (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
        UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] groupTangentConjugation I g X)) ∧ φ z = z) :
    ∃ c : ℂ, ∀ f : ManifoldTestFunction I G,
      operatorTrace (π.integratedAction I μ (leftRegularTestEnvelopingAction I z f)) =
        c * operatorTrace (π.integratedAction I μ f) := by
  obtain ⟨c, hc⟩ := SmoothVectorManifold.exists_smul_of_adjointInvariant I π.action
    π.unitary π.irreducible z hz
  refine ⟨c, fun f => ?_⟩
  have hop : π.integratedAction I μ (leftRegularTestEnvelopingAction I z f) =
      c • π.integratedAction I μ f := by
    apply ContinuousLinearMap.ext
    intro v
    have h := congrArg Subtype.val (π.smoothIntegratedAction_enveloping_apply I μ z f v)
    exact h.trans (hc (π.smoothIntegratedAction I μ f v))
  rw [hop, operatorTrace_smul c _ (hTrace f)]

end Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation

namespace Langlands.Archimedean

universe uE uH uG uV

/-- Trace-class integrated actions of an irreducible unitary representation
satisfy the trace eigen-equation for every adjoint-invariant enveloping element. -/
def IntegratedCharacterEigenStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (G : Type uG) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G],
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    letI : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    ∀ (K : Subgroup G) (π : IrreducibleUnitaryHilbertRepresentation.{uG,uV} G K)
      (μ : Measure G) [μ.IsHaarMeasure],
      (∀ f, IsTraceClass (π.integratedAction I μ f)) →
      ∀ z : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G),
        (∀ g : G, ∃ φ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₐ[ℂ]
            UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G),
          (∀ (c : ℂ) (X : GroupLieAlgebra I G),
            φ (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
              UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] groupTangentConjugation I g X)) ∧ φ z = z) →
        ∃ c : ℂ, ∀ f : ManifoldTestFunction I G,
          operatorTrace (π.integratedAction I μ (leftRegularTestEnvelopingAction I z f)) =
            c * operatorTrace (π.integratedAction I μ f)

theorem integratedCharacterEigen : IntegratedCharacterEigenStatement.{uE,uH,uG,uV} := by
  intro E _ _ _ H _ I _ G _ _ _ _ _ _ _ _ K π μ _ hTrace z hz
  exact π.exists_operatorTrace_enveloping_eigenvalue I μ hTrace z hz

end Langlands.Archimedean
