import Langlands.Representation.RealReductive.AdmissibleTraceDistribution
import Langlands.Representation.RealReductive.FullSliceLocalTraceCovariance
import Langlands.Representation.Archimedean.HarishChandraCharacterEigendistribution

/-! # The global character as an invariant manifold distribution -/

noncomputable section

open MeasureTheory Set TopologicalSpace Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.Archimedean
open scoped ContDiff Distributions Manifold NNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {π : HilbertRepresentation.{v, w} G}
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Test" => ManifoldTestFunction I G

namespace HasGlobalCharacter

open private Langlands.RealReductive.globalTraceValue from
  Langlands.Representation.RealReductive.Character
open private Langlands.RealReductive.hasGlobalTrace_iff
  Langlands.RealReductive.globalIntegratedOperator from
  Langlands.Representation.RealReductive.GlobalCharacterProof

omit [μ.IsHaarMeasure] in
set_option backward.isDefEq.respectTransparency false in
/-- Continuity of the character in exponential charts implies the distribution
bounds in the chart derivative seminorms. -/
theorem isDistribution_manifoldTrace_of_chartContinuity (h : HasGlobalCharacter R π μ) :
    ManifoldTestFunction.IsDistribution h.manifoldTrace := by
  let := R.t2Space
  intro x L hL hTarget
  let K : Compacts R.lieAlgebra := ⟨L, hL⟩
  let Ω : Opens R.lieAlgebra := ⟨(R.expChart x).target, (R.expChart x).open_target⟩
  have hK : (K : Set R.lieAlgebra) ⊆ Ω := by
    rw [extChartAt_target] at hTarget
    exact fun y hy => (hTarget hy).1
  let t := ManifoldTestFunction.ofChartTest I x K hTarget
  let d := h.manifoldTrace.comp t
  have hd : Continuous d := by
    apply ((h.2.2.2.2 x).comp (_root_.TestFunction.continuous_ofSupportedIn hK)).congr
    intro φ
    change Langlands.RealReductive.globalTraceValue π μ _ = Langlands.RealReductive.globalTraceValue π μ (t φ).val
    apply congrArg (Langlands.RealReductive.globalTraceValue π μ)
    funext g
    dsimp only [t]
    rw [ManifoldTestFunction.ofChartTest_apply, extChartAt_source]
    rfl
  let a := (normSeminorm ℂ ℂ).comp d
  have ha : Continuous a := hd.norm
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_sum_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℂ R.lieAlgebra ℂ ⊤ K) a ha
  refine ⟨s.sup id, C, C.2, fun f hf => ?_⟩
  let φ := ManifoldTestFunction.toChartTest I x K hTarget f hf
  have ht : t φ = f := ManifoldTestFunction.ofChartTest_toChartTest I x K hTarget f hf
  let r := ContDiffMapSupportedIn.seminorm ℂ R.lieAlgebra ℂ ⊤ K
  have hsum : (∑ j ∈ s, r j) φ = ∑ j ∈ s, r j φ := by
    change FunLike.coeAddMonoidHom _ _ _ (∑ j ∈ s, r j) φ = _
    rw [map_sum, Finset.sum_apply]
    rfl
  calc
    ‖h.manifoldTrace f‖ = a φ := by change _ = ‖h.manifoldTrace (t φ)‖; rw [ht]
    _ ≤ (C : ℝ) * ∑ j ∈ s, r j φ := by
      have hb := hC φ
      change a φ ≤ (C • ∑ j ∈ s, r j) φ at hb
      simpa only [smul_apply, NNReal.smul_def, smul_eq_mul, hsum] using hb
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ C.2
      refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => r j φ) (t := Finset.range (s.sup id + 1))
        (fun j hj => Finset.mem_range_succ_iff.2 (Finset.le_sup (f := id) hj))
        (fun j _ _ => apply_nonneg _ _)).trans ?_
      exact Finset.sum_le_sum fun j _ =>
        ManifoldTestFunction.seminorm_toChartTest_le I x K hTarget f hf j

/-- The compactly supported operator integral realizes the character. -/
theorem manifoldTrace_eq (h : HasGlobalCharacter R π μ) (f : Test) :
    h.manifoldTrace f = operatorTrace (integratedCompactSupportAction π.action
      π.continuous_action μ (globalTestWeight R f)) :=
  ((Langlands.RealReductive.hasGlobalTrace_iff R π μ f _).mp (h.2.1 f)).2.symm

set_option backward.isDefEq.respectTransparency false in
/-- A global character is an invariant distribution. Conjugation of the
integrated operator is a similarity even for nonunitary actions. -/
theorem invariant_manifoldTrace (h : HasGlobalCharacter R π μ) :
    IsConjugationInvariantDistribution I h.manifoldTrace := by
  refine ⟨h.isDistribution_manifoldTrace_of_chartContinuity, fun a f => ?_⟩
  let := R.t2Space
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  let : μ.IsMulRightInvariant := R.isMulRightInvariant_of_isHaarMeasure μ
  let b := (Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)
  have hb : MeasurePreserving b μ μ :=
    (measurePreserving_mul_right μ a⁻¹).comp (measurePreserving_mul_left μ a)
  let T (q : Test) := integratedCompactSupportAction π.action π.continuous_action μ (globalTestWeight R q)
  let L := π.action a⁻¹
  let M := π.action a
  have hML : M.comp L = ContinuousLinearMap.id ℂ π.Space := by
    change π.action a * π.action a⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  have hact (y : G) : L.comp ((π.action (b y)).comp M) = π.action y := by
    change π.action a⁻¹ * (π.action (a * y * a⁻¹) * π.action a) = π.action y
    rw [← map_mul, ← map_mul, inv_mul_cancel_right, inv_mul_cancel_left]
  have he : T (conjugateManifoldTest I a f) = (L.comp (T f)).comp M := by
    ext1 v
    let F (y : G) := f.val y • π.action y (M v)
    have hF : Integrable F μ := integrable_compactSupport_action π.action π.continuous_action μ
      (globalTestWeight R f) (M v)
    change (∫ y, f.val (b y) • π.action y v ∂μ) = L (∫ y, F y ∂μ)
    rw [← L.integral_comp_comm hF, ← hb.integral_comp b.measurableEmbedding (fun y => L (F y))]
    apply integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [F, map_smul]
    exact congrArg (fun q : π.Space →L[ℂ] π.Space => f.val (b y) • q v) (hact y).symm
  have htc : IsTraceClass (T f) :=
    ((Langlands.RealReductive.hasGlobalTrace_iff R π μ f _).mp (h.2.1 f)).1
  have hc := operatorTraceCyclicity _ _ (T f) L M htc
  rw [h.manifoldTrace_eq, h.manifoldTrace_eq]
  change operatorTrace (T (conjugateManifoldTest I a f)) = operatorTrace (T f)
  rw [he, hc.2.2, hML, ContinuousLinearMap.comp_id]

end HasGlobalCharacter

end Langlands.RealReductive
