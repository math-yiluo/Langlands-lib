import Langlands.Representation.RealReductive.GlobalCharacterProof
import Langlands.Representation.RealReductive.RegularCartanCharacterRoundTrip
import Langlands.Representation.RealReductive.FullSliceEnvelopingIntegration
import Langlands.Representation.RealReductive.TensoringTrace

/-! # The trace distribution of an admissible representation on a full slice -/

noncomputable section

open MeasureTheory Set TopologicalSpace Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.Algebra
open scoped ContDiff Distributions Manifold BigOperators

set_option autoImplicit false

namespace Langlands.RealReductive

open private globalIntegratedOperator hasGlobalTrace_iff
  from Langlands.Representation.RealReductive.GlobalCharacterProof
open private globalTraceValue from Langlands.Representation.RealReductive.Character

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {π : HilbertRepresentation.{v, w} G} [MeasurableSpace G] [BorelSpace G] {μ : Measure G}

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Test" => ManifoldTestFunction I G
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞
private local instance : LieGroup I (minSmoothness ℝ 3) G := R.lieGroup _

/-- The global character on smooth compactly supported manifold tests. -/
def HasGlobalCharacter.manifoldTrace (h : HasGlobalCharacter R π μ) : Test →ₗ[ℂ] ℂ where
  toFun f := character π μ (R := R) f
  map_add' f g := h.2.2.1 f g
  map_smul' c f := h.2.2.2.1 c f

set_option backward.isDefEq.respectTransparency false in
theorem HasGlobalCharacter.manifoldTrace_apply [T2Space G] [SecondCountableTopology G]
    [μ.IsHaarMeasure] (h : HasGlobalCharacter R π μ) (f : Test) :
    IsTraceClass (integratedManifoldTestAction I π.action π.continuous_action μ f) ∧
    h.manifoldTrace f = operatorTrace (integratedManifoldTestAction I π.action π.continuous_action μ f) := by
  obtain ⟨hc, ht⟩ := (hasGlobalTrace_iff R π μ f _).mp (h.2.1 f)
  exact ⟨hc, ht.symm⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Chart continuity of a global character implies the finite derivative bounds
for distributions on manifold tests. -/
theorem HasGlobalCharacter.isDistribution_manifoldTrace [T2Space G] [SecondCountableTopology G]
    (h : HasGlobalCharacter R π μ) : ManifoldTestFunction.IsDistribution h.manifoldTrace := by
  intro x L hL hTarget
  let K : Compacts R.lieAlgebra := ⟨L, hL⟩
  let Ω : Opens R.lieAlgebra := ⟨(R.expChart x).target, (R.expChart x).open_target⟩
  have hK : (K : Set R.lieAlgebra) ⊆ Ω := by
    rw [extChartAt_target] at hTarget
    exact fun y hy => (hTarget hy).1
  let T := h.manifoldTrace.comp (ManifoldTestFunction.ofChartTest I x K hTarget)
  have hT : Continuous T := by
    apply ((h.2.2.2.2 x).comp (TestFunction.ofSupportedInCLM ℂ (K := K) hK).continuous).congr
    intro φ
    change _ = character π μ (R := R) (ManifoldTestFunction.ofChartTest I x K hTarget φ)
    unfold character
    apply congrArg (globalTraceValue π μ)
    funext y
    change _ = (ManifoldTestFunction.ofChartTest I x K hTarget φ : G → ℂ) y
    rw [ManifoldTestFunction.ofChartTest_apply, extChartAt_source]
    rfl
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℂ R.lieAlgebra ℂ ⊤ K)
    ((normSeminorm ℂ ℂ).comp T) hT.norm
  refine ⟨s.sup id, C, C.2, fun f hf => ?_⟩
  let g := ManifoldTestFunction.toChartTest I x K hTarget f hf
  have he : T g = h.manifoldTrace f := congrArg h.manifoldTrace
    (ManifoldTestFunction.ofChartTest_toChartTest I x K hTarget f hf)
  rw [← he]
  have hn := fun j => ManifoldTestFunction.chartDerivativeSup_nonneg I x L j f
  refine (hC g).trans (mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le
    (Finset.sum_nonneg fun j _ => hn j) fun j hj => ?_) C.2)
  exact (ManifoldTestFunction.seminorm_toChartTest_le I x K hTarget f hf j).trans
    (Finset.single_le_sum (fun i _ => hn i) (Finset.mem_range_succ_iff.mpr (Finset.le_sup (f := id) hj)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Conjugating a manifold test leaves the trace distribution unchanged. -/
theorem HasGlobalCharacter.isConjugationInvariantDistribution_manifoldTrace
    [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] (h : HasGlobalCharacter R π μ) :
    IsConjugationInvariantDistribution I h.manifoldTrace := by
  let : μ.IsMulRightInvariant := R.isMulRightInvariant_of_isHaarMeasure μ
  refine ⟨h.isDistribution_manifoldTrace, fun a f => ?_⟩
  let b := (Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)
  have hb : MeasurePreserving b μ μ :=
    (measurePreserving_mul_right μ a⁻¹).comp (measurePreserving_mul_left μ a)
  let B := integratedManifoldTestAction I π.action π.continuous_action μ
  have he : B (conjugateManifoldTest I a f) =
      ((π.action a⁻¹).comp (B f)).comp (π.action a) := by
    ext v
    let F (x : G) := f.val x • π.action x (π.action a v)
    have hv : Continuous (fun x : G => π.action x (π.action a v)) :=
      π.continuous_action.comp (continuous_id.prodMk continuous_const)
    have hi : Integrable F μ :=
      (f.contMDiff.continuous.smul hv).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
    change (∫ x, f.val (b x) • π.action x v ∂μ) = π.action a⁻¹ (∫ x, F x ∂μ)
    rw [← (π.action a⁻¹).integral_comp_comm hi, ← hb.integral_comp b.measurableEmbedding
      (fun x => π.action a⁻¹ (F x))]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    have hx : a⁻¹ * b x * a = x := by change a⁻¹ * (a * x * a⁻¹) * a = x; group
    have hπ : π.action a⁻¹ (π.action (b x) (π.action a v)) = π.action x v := by
      simpa only [map_mul, mul_apply_eq_comp] using congrArg (fun y => π.action y v) hx
    simp only [F, map_smul, hπ]
  have hm : (π.action a).comp (π.action a⁻¹) = ContinuousLinearMap.id ℂ π.Space := by
    change π.action a * π.action a⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  have hc := operatorTraceCyclicity _ _ (B f) (π.action a⁻¹) (π.action a)
    (h.manifoldTrace_apply f).1
  rw [(h.manifoldTrace_apply _).2, (h.manifoldTrace_apply f).2]
  change operatorTrace (B _) = operatorTrace (B f)
  rw [he, hc.2.2, hm, ContinuousLinearMap.comp_id]

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {ν : Measure R.zeroGroup} [ν.IsHaarMeasure]

set_option backward.isDefEq.respectTransparency false in
/-- On a full slice the trace distribution has the central character of the
Harish-Chandra module, transported to exponential coordinates. -/
theorem HasGlobalCharacter.hasDistributionCentralCharacter_manifoldTrace
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (h : HasGlobalCharacter R π (ν.map (R.fullSliceEquiv h₀)))
    (ξ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hξ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) ξ) :
    HasDistributionCentralCharacter h.manifoldTrace (R.expChartCentralCharacter ξ) := by
  let := R.t2Space
  let := R.secondCountableTopology
  let m := ν.map (R.fullSliceEquiv h₀)
  let : m.IsHaarMeasure := h.1
  let B := integratedManifoldTestAction I π.action π.continuous_action m
  let E := R.fullSliceTestEquiv (χ := 1) h₀ hs
  have hB (f : Test) : B f = integratedOperator π ν (E f) :=
    ContinuousLinearMap.ext fun v => (R.integratedOperator_fullSliceTestEquiv h₀ hs ν π f v).symm
  intro z f
  let e := LieEnvelopingEquiv.center R.expChartEnvelopingEquiv
  let z₀ := e.symm z
  have hz : R.chartEnvelopingHom z₀.val = z.val :=
    (R.chartEnvelopingHom_eq_expChartEnvelopingEquiv _).trans
      (congrArg Subtype.val (e.apply_symm_apply z))
  have he : E (leftRegularTestEnvelopingAction I z.val f) =
      R.fullSliceEnvelopingTest h₀ hs z₀.val (E f) := by rw [← hz]; rfl
  rw [(h.manifoldTrace_apply _).2, (h.manifoldTrace_apply f).2]
  change operatorTrace (B _) = ξ z₀ * operatorTrace (B f)
  rw [hB, he, integratedOperator_fullSliceEnvelopingTest_eq_smul π ν hR h₀ hs hadm ξ hξ,
    ← hB, operatorTrace_smul _ _ (h.manifoldTrace_apply f).1]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
omit [MeasurableSpace G] [BorelSpace G] in
/-- An admissible Hilbert representation with bounded compact multiplicities
and scalar infinitesimal character has a local regular trace density with
that character on its smooth germs. -/
theorem RealReductiveGroup.exists_localRegularTraceDensity_with_centralGerms
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (χ : R.splitComponent →* ℂˣ) (ν : Measure R.zeroGroup) [ν.IsHaarMeasure]
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    {C : ℝ} (hC : HasKTypeMultiplicityBound R π C)
    (ξ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hξ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) ξ) :
    ∃ Θ : G → ℂ, IsLocalRegularTraceDensity π χ ν Θ ∧
      HasRegularEigenfunctionGerms Θ (R.expChartCentralCharacter ξ) := by
  let := R.t2Space
  let := R.secondCountableTopology
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let e := R.fullSliceEquiv h₀
  let m := ν.map e
  let : m.IsHaarMeasure := e.isHaarMeasure_map ν
  have h := (globalCharacter A G R hR π C hadm hC m ν).1
  have hd := h.hasDistributionCentralCharacter_manifoldTrace hR h₀ hs hadm ξ hξ
  obtain ⟨Θ, hΘ, hgerm⟩ := h.isConjugationInvariantDistribution_manifoldTrace.exists_regularEigenfunctionGerms
    m (R.isHarishChandraClass hR) (R.isMulRightInvariant_of_isHaarMeasure m) hd
  have hreg : R.regularSet ⊆ Set.ofPred (IsHarishChandraRegular (G := G) I) :=
    fun _ hx => R.isHarishChandraRegular_of_isRegular hR hx
  refine ⟨Θ, ⟨hΘ.1.continuousOn.mono hreg, fun x hx =>
    ⟨⟨R.regularSet, R.isOpen_regularSet⟩, hx, Subset.rfl, ?_⟩⟩, hgerm⟩
  intro f hf
  let p := (R.fullSliceTestEquiv (χ := χ) h₀ hs).symm f
  obtain ⟨hi, ht⟩ := hΘ.2.2 p (hf.trans hreg)
  let emb := e.toHomeomorph.measurableEmbedding
  refine ⟨emb.integrable_map_iff.mp hi, (hasTraceOn_iff_integratedOperator π ν f _).mpr ?_⟩
  have he : integratedOperator π ν f = integratedManifoldTestAction I π.action π.continuous_action m p :=
    ContinuousLinearMap.ext fun v => R.integratedOperator_fullSliceTestEquiv (χ := χ) h₀ hs ν π p v
  rw [he]
  exact ⟨(h.manifoldTrace_apply p).1, (h.manifoldTrace_apply p).2.symm.trans
    (ht.trans (emb.integral_map (fun y : G => f.val y * Θ y)))⟩

end Langlands.RealReductive
