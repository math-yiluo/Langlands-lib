import Langlands.Geometry.Manifold.SmoothGroupWeakIntegral
import Langlands.Representation.Archimedean.UnitaryTraceDetection
import Langlands.Representation.RealReductive.GlobalCharacterProof
import Langlands.Representation.RealReductive.UnitaryTraceSeparation

/-! # Separation of ordinary characters of unitary representations -/

set_option autoImplicit false

noncomputable section

open Function MeasureTheory Set TopologicalSpace
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean Langlands.LinearLieGroup
open scoped BigOperators CompactlySupported ContDiff InnerProductSpace Manifold

namespace Langlands.RealReductive

open private globalIntegratedOperator hasGlobalTrace_iff
  from Langlands.Representation.RealReductive.GlobalCharacterProof
open private eq_zero_of_integral_tests
  from Langlands.Geometry.Manifold.SmoothGroupWeakIntegral

universe u v w i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- Left translation preserves the ordinary smooth compactly supported test space. -/
def globalLeftTranslateTest (z : G) : GlobalTestFunction R →ₗ[ℂ] GlobalTestFunction R where
  toFun f := by
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    have hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f.val := f.property.1
    exact ⟨fun g => f.val (z⁻¹ * g),
      hf.comp (contMDiff_const.mul contMDiff_id), f.property.2.comp_homeomorph (Homeomorph.mulLeft z⁻¹)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem globalLeftTranslateTest_apply (z : G) (f : GlobalTestFunction R) (g : G) :
    (globalLeftTranslateTest R z f).val g = f.val (z⁻¹ * g) := rfl

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

private theorem globalIntegratedOperator_leftTranslate (π : HilbertRepresentation.{v, w} G)
    (z : G) (f : GlobalTestFunction R) :
    globalIntegratedOperator R π μ (globalLeftTranslateTest R z f) =
      (π.action z).comp (globalIntegratedOperator R π μ f) := by
  ext x
  change (∫ g, (globalLeftTranslateTest R z f).val g • π.action g x ∂μ) =
    π.action z (∫ g, f.val g • π.action g x ∂μ)
  have hi : Integrable (fun g => f.val g • π.action g x) μ := by
    simpa only [globalTestWeight_apply] using
      integrable_compactSupport_action π.action π.continuous_action μ (globalTestWeight R f) x
  rw [← integral_mul_left_eq_self
    (fun g => (globalLeftTranslateTest R z f).val g • π.action g x) z,
    ← (π.action z).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with g
  simp only [globalLeftTranslateTest_apply, inv_mul_cancel_left, map_smul, map_mul]
  rfl

private theorem exists_globalIntegratedOperator_ne_zero (π : HilbertRepresentation.{v, w} G)
    (hπ : Nontrivial π.Space) :
    ∃ f : GlobalTestFunction R, globalIntegratedOperator R π μ f ≠ 0 := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let : T2Space G := R.isEmbedding.t2Space
  let : SecondCountableTopology G := R.secondCountableTopology
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
  let d := innerSL ℂ x
  let m (g : G) := d (π.action g x)
  have hm : Continuous m :=
    d.continuous.comp (π.continuous_action.comp (continuous_id.prodMk continuous_const))
  by_contra! hzero
  have hvanish : m = 0 := by
    refine eq_zero_of_integral_tests (E := R.lieAlgebra) (ν := μ) hm (fun f hf hc => ?_)
    let f₀ : GlobalTestFunction R := ⟨f, hf, hc⟩
    have hi := integrable_compactSupport_action π.action π.continuous_action μ
      (globalTestWeight R f₀) x
    have h := d.integral_comp_comm hi
    change (∫ g, d (f g • π.action g x) ∂μ) = d (globalIntegratedOperator R π μ f₀ x) at h
    simpa only [map_smul, smul_eq_mul, mul_comm, hzero f₀, zero_apply,
      map_zero, m] using h
  have hone := congrFun hvanish 1
  change ⟪x, π.action 1 x⟫_ℂ = 0 at hone
  rw [map_one, one_apply_eq_self] at hone
  exact hx (inner_self_eq_zero.mp hone)

/-- Ordinary distribution characters of pairwise inequivalent irreducible
unitary representations that admit global characters are linearly independent. -/
theorem globalCharacter_linearIndependent_of_pairwise_inequivalent {κ : Type i} [Fintype κ]
    (π : κ → HilbertRepresentation.{v, w} G)
    (hu : ∀ a, (π a).IsUnitary) (hirr : ∀ a, (π a).IsIrreducible)
    (hsep : ∀ a b, a ≠ b → ¬ (π a).IsEquivalent (π b))
    (hchar : ∀ a, HasGlobalCharacter R (π a) μ) (c : κ → ℂ)
    (h : ∀ f : GlobalTestFunction R, (∑ a, c a * character (π a) μ f) = 0)
    (a : κ) : c a = 0 := by
  classical
  have htrace (b : κ) (f : GlobalTestFunction R) :=
    (hasGlobalTrace_iff R (π b) μ f _).mp ((hchar b).2.1 f)
  obtain ⟨f, hf⟩ := exists_globalIntegratedOperator_ne_zero R μ (π a) (hirr a).1
  let B (b : κ) := c b • globalIntegratedOperator R (π b) μ f
  have hB (b : κ) : IsTraceClass (B b) :=
    isTraceClass_smul _ _ (htrace b f).1
  have htrans (b : κ) (z : G) :
      operatorTrace (((π b).action z).comp (B b)) =
        c b * character (π b) μ (globalLeftTranslateTest R z f) := by
    dsimp only [B]
    rw [ContinuousLinearMap.comp_smul, ← globalIntegratedOperator_leftTranslate,
      operatorTrace_smul _ _ (htrace b _).1, (htrace b _).2]
  have hsum (z : G) : (∑ b, operatorTrace (((π b).action z).comp (B b))) = 0 := by
    simp only [htrans, h]
  have hz : B a = 0 := by
    by_contra hne
    obtain ⟨z, hz⟩ := unitaryTraceDetection G (π a).Space (π a).action (hu a) (hirr a)
      (B a) (hB a) hne
    exact hz (HilbertRepresentation.operatorTrace_comp_eq_zero_of_sum_eq_zero π hu hirr hsep B hB
      hsum a z)
  exact (smul_eq_zero.mp hz).resolve_right hf

end Langlands.RealReductive
