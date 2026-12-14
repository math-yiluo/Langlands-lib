import Langlands.Representation.RealReductive.CompactConjugationBump
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.RegularCharacterTranslation
import Langlands.Representation.RealReductive.GlobalizationUniqueness
import Langlands.Representation.RealReductive.ZeroGroupHaar

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Langlands.Analysis.OperatorIdeals
open scoped Topology

namespace Langlands.RealReductive

universe u v w

private theorem uniform_smoothing {X H E : Type*} [TopologicalSpace X] [TopologicalSpace H]
    [One H] [MeasurableSpace H] (μ : Measure H) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {S : Set X} (hS : IsCompact S) (f : ℕ → H → ℂ)
    (hf : ∀ n, (∫ g, f n g ∂μ) = 1) (hf' : ∀ n, (∫ g, ‖f n g‖ ∂μ) = 1)
    (hu : ∀ V ∈ 𝓝 (1 : H), ∀ᶠ n in atTop, Function.support (f n) ⊆ V)
    (F : X → H → E) (hc : ∀ x ∈ S, ContinuousAt (Function.uncurry F) (x, 1))
    (hi : ∀ n x, Integrable (fun g => f n g • F x g) μ) :
    TendstoUniformlyOn (fun n x => ∫ g, f n g • F x g ∂μ) (fun x => F x 1) atTop S := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let U := {p : X × H | ‖F p.1 p.2 - F p.1 1‖ < ε / 2}
  have hsub : S ×ˢ {(1 : H)} ⊆ interior U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain rfl : y = 1 := hy
    apply mem_interior_iff_mem_nhds.mpr
    have hc' : ContinuousAt (fun p : X × H => F p.1 1) (x, (1 : H)) :=
      (hc x hx).comp (x := (x, (1 : H))) (f := fun p : X × H => (p.1, (1 : H)))
        (continuous_fst.prodMk continuous_const).continuousAt
    exact ((hc x hx).sub hc').norm (gt_mem_nhds (by simpa using half_pos hε))
  obtain ⟨A, V, -, hV, hSA, hV1, hAV⟩ :=
    generalized_tube_lemma hS isCompact_singleton isOpen_interior hsub
  filter_upwards [hu V (hV.mem_nhds (hV1 (mem_singleton _)))] with n hn x hx
  have hfi : Integrable (f n) μ := Integrable.of_integral_ne_zero ((hf n).trans_ne one_ne_zero)
  have heq : F x 1 = ∫ g, f n g • F x 1 ∂μ := by rw [integral_smul_const, hf, one_smul]
  rw [dist_comm, dist_eq_norm]
  conv_lhs => arg 1; rhs; rw [heq]
  rw [← integral_sub (hi n x) (hfi.smul_const _)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hfi.norm.mul_const (ε / 2)) ?_) ?_
  · filter_upwards with g
    rw [← smul_sub, norm_smul]
    by_cases h : f n g = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (le_of_lt (show ‖F x g - F x 1‖ < ε / 2 from
      (interior_subset (s := U) (a := (x, g))) (hAV (a := (x, g)) ⟨hSA hx, hn h⟩))) (norm_nonneg _)
  · rw [integral_mul_const, hf', one_mul]
    exact half_lt_self hε

namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [ConnectedSpace G]
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (π : HilbertRepresentation.{v, w} G)

private theorem compactConjugation_commute (f : TestFunction R 1)
    (hf : ∀ (k : R.maximalCompact) (g : G), f.val ((k : G) * g * (k : G)⁻¹) = f.val g)
    (k : R.maximalCompact) (x : π.Space) :
    integratedOperator π μ f (π.action (k : G) x) = π.action (k : G) (integratedOperator π μ f x) := by
  let := R.isMulRightInvariant_zeroGroup_haar R.isInnerType_of_connectedSpace μ
  let a : R.zeroGroup := ⟨k, R.maximalCompact_le_zeroGroup k.2⟩
  rw [integratedOperator_apply, integratedOperator_apply,
    ← (π.action (k : G)).integral_comp_comm (integrable_testFunction_action π μ f x)]
  let F (g : R.zeroGroup) := f.val g • π.action (g : G) (π.action (k : G) x)
  have he : (∫ g, F (a * g * a⁻¹) ∂μ) = ∫ g, F g ∂μ :=
    (integral_mul_left_eq_self (μ := μ) (fun g => F (g * a⁻¹)) a).trans
      (integral_mul_right_eq_self _ _)
  refine he.symm.trans (integral_congr_ae (ae_of_all _ fun g => ?_))
  change f.val ((k : G) * g * (k : G)⁻¹) • π.action ((k : G) * g * (k : G)⁻¹)
    (π.action (k : G) x) = π.action (k : G) (f.val g • π.action (g : G) x)
  rw [hf, map_smul, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
    inv_mul_cancel_right]

private theorem translated_smoothing_trace {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) π 1 μ Θ) (f : TestFunction R 1)
    (z : R.zeroGroup) :
    Integrable (fun g : R.zeroGroup => f.val g • Θ (z * g)) μ ∧
    IsTraceClass (π.action (z : G) ∘L integratedOperator π μ f) ∧
    operatorTrace (π.action (z : G) ∘L integratedOperator π μ f) =
      ∫ g : R.zeroGroup, f.val g • Θ (z * g) ∂μ := by
  let fz := R.leftTranslateTestFunction R.isInnerType_of_connectedSpace z f
  have hz : (fun g : R.zeroGroup => f.val g • Θ (z * g)) =
      (fun g : R.zeroGroup => fz.val g * Θ g) ∘ (z * ·) := by
    ext g
    simp [fz, smul_eq_mul]
  rw [hz]
  refine ⟨(measurePreserving_mul_left μ z).integrable_comp_of_integrable (hΘ.2.1 _ fz.property), ?_⟩
  have hT : integratedOperator π μ fz = π.action (z : G) ∘L integratedOperator π μ f := by
    ext x
    rw [ContinuousLinearMap.comp_apply, integratedOperator_apply, integratedOperator_apply,
      ← (π.action (z : G)).integral_comp_comm (integrable_testFunction_action π μ f x),
      ← integral_mul_left_eq_self (μ := μ) (fun y : R.zeroGroup =>
        fz.val y • π.action (y : G) x) z]
    apply integral_congr_ae
    filter_upwards with y
    simp [fz, map_mul, ContinuousLinearMap.mul_def]
  rw [← hT, Function.comp_def, integral_mul_left_eq_self (μ := μ) (fun g : R.zeroGroup => fz.val g * Θ g) z]
  exact (hasTraceOn_iff_integratedOperator π μ fz _).mp (hΘ.2.2 _ fz.property)

/-- Compact-equivariant trace class contractions approaching the identity
strongly, whose translated traces converge uniformly over compact regular sets. -/
theorem exists_compactCartanSmoothing (hu : π.IsUnitary)
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (h𝔱 : R.IsCompactCartan 𝔱)
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction (R := R) π 1 μ Θ)
    {θ : 𝔱 → ℂ} (hθ : ∀ (X : 𝔱) (g : R.zeroGroup), (g : G) = R.exp X → θ X = Θ g)
    {S : Set 𝔱} (hS : IsCompact S) (hr : ∀ X ∈ S, R.IsRegular (R.exp (X : R.lieAlgebra))) :
    ContinuousOn θ S ∧ ∃ T : ℕ → π.Space →L[ℂ] π.Space,
      (∀ n, IsTraceClass (T n)) ∧ (∀ n x, ‖T n x‖ ≤ ‖x‖) ∧
      (∀ x, Tendsto (fun n => T n x) atTop (𝓝 x)) ∧
      (∀ n (k : R.maximalCompact) x, T n (π.action (k : G) x) = π.action (k : G) (T n x)) ∧
      (∀ n (X : 𝔱), IsTraceClass (π.action (R.exp X) ∘L T n)) ∧
      TendstoUniformlyOn (fun n (X : 𝔱) => operatorTrace (π.action (R.exp X) ∘L T n)) θ atTop S := by
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan h𝔱
  obtain ⟨f, hf, hf', hk, hsh⟩ := R.exists_compactConjugationSequence μ h₀
    (R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱)
  let a (n : ℕ) (g : R.zeroGroup) := (f n).val g
  let z (X : 𝔱) := (R.fullSliceEquiv h₀).symm (R.exp X)
  have hz : Continuous z := (R.fullSliceEquiv h₀).symm.continuous.comp
    (R.continuous_exp.comp continuous_subtype_val)
  have he : θ = Θ ∘ z := funext fun X => hθ X (z X) rfl
  have ht (n : ℕ) (X : 𝔱) := R.translated_smoothing_trace μ π hΘ (f n) (z X)
  rw [he]
  refine ⟨hΘ.1.comp hz.continuousOn (fun X hX => hr X hX), fun n => integratedOperator π μ (f n),
    fun n => ((hasTraceOn_iff_integratedOperator π μ (f n) _).mp (hΘ.2.2 _ (f n).property)).1,
    fun n x => ?_, fun x => ?_, fun n => R.compactConjugation_commute μ π (f n) (hk n),
    fun n X => (ht n X).2.1, ?_⟩
  · rw [integratedOperator_apply]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [norm_smul, HilbertRepresentation.norm_action_of_isUnitary hu, integral_mul_const,
      hf', one_mul]
    exact le_rfl
  · let F (_ : Unit) (g : R.zeroGroup) := π.action (g : G) x
    have hc : Continuous (Function.uncurry F) := π.continuous_action.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)
    have h := uniform_smoothing μ (isCompact_singleton (x := ())) a hf hf' hsh F
      (fun _ _ => hc.continuousAt) (fun n _ => integrable_testFunction_action π μ (f n) x)
    simpa only [integratedOperator_apply, F, a, Subgroup.coe_one, map_one,
      one_apply_eq_self] using h.tendsto_at (mem_singleton ())
  · let F (X : 𝔱) (g : R.zeroGroup) := Θ (z X * g)
    have hc (X : 𝔱) (hX : X ∈ S) : ContinuousAt (Function.uncurry F) (X, 1) := by
      have hop : IsOpen {g : R.zeroGroup | R.IsRegular (g : G)} :=
        R.isOpen_regularSet.preimage continuous_subtype_val
      apply ContinuousAt.comp (f := fun p : 𝔱 × R.zeroGroup => z p.1 * p.2)
        (g := Θ) _ ((hz.comp continuous_fst).mul continuous_snd).continuousAt
      apply hΘ.1.continuousAt
      apply hop.mem_nhds
      change R.IsRegular ((z X * 1 : R.zeroGroup) : G)
      rw [mul_one]
      exact hr X hX
    have h := uniform_smoothing μ hS a hf hf' hsh F hc (fun n X => (ht n X).1)
    have hEq (n : ℕ) (X : 𝔱) : operatorTrace (π.action (R.exp X) ∘L integratedOperator π μ (f n)) =
        ∫ g, a n g • F X g ∂μ := (ht n X).2.2
    simp_rw [hEq]
    simpa only [F, mul_one, Function.comp_def] using h

end RealReductiveGroup
end Langlands.RealReductive
