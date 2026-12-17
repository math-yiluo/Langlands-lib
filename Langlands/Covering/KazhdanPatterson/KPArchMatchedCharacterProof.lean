import Langlands.Covering.KazhdanPatterson.KPArchMatchedCharacterStatement
import Langlands.Covering.KazhdanPatterson.KPArchTestSquareProof
import Langlands.TraceFormula.ArchimedeanCharacterKernels
import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassProof
import Langlands.Representation.Archimedean.HarishChandraCharacterDistribution

/-! # A common phase and genuine square traces from absolute character matching -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.TraceFormula ArchimedeanUnitary
open scoped ContDiff Manifold

attribute [local irreducible] IsTraceClass leftModulus operatorTrace

private theorem phase_of_pair_norm {B F : Type} [AddCommGroup B] [Module ℂ B]
    [AddCommGroup F] [Module ℂ F] (M : Submodule ℂ (B × F))
    (q : B →ₗ[ℂ] ℂ) (t : F →ₗ[ℂ] ℂ)
    (h : ∀ p ∈ M, ‖t p.2‖ = ‖q p.1‖) {u : B × F} (hu : u ∈ M) (htu : t u.2 ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ p ∈ M, t p.2 = z * q p.1 := by
  have hqu : q u.1 ≠ 0 := norm_ne_zero_iff.mp ((h u hu) ▸ norm_ne_zero_iff.mpr htu)
  refine ⟨t u.2 / q u.1, by rw [norm_div, h u hu, div_self (norm_ne_zero_iff.mpr hqu)], ?_⟩
  intro p hp
  have e := h _ (M.sub_mem (M.smul_mem (q u.1) hp) (M.smul_mem (q p.1) hu))
  change ‖t (q u.1 • p.2 - q p.1 • u.2)‖ = ‖q (q u.1 • p.1 - q p.1 • u.1)‖ at e
  simp only [map_sub, map_smul, smul_eq_mul, mul_comm (q p.1) (q u.1), sub_self,
    norm_zero, norm_eq_zero, sub_eq_zero] at e
  rw [div_mul_eq_mul_div, eq_div_iff hqu, mul_comm, e, mul_comm]

private def ordinaryCharacter {K : Type} [Field K] [NumberField K]
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (ν : Measure (InfiniteAdelicGL K 2)) [ν.IsHaarMeasure]
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (σ : InfiniteAdelicGL K 2 →* (X →L[ℂ] X)) (hσ : IsIrreducibleUnitaryRepresentation σ) :
    SmoothCompactKernel K 2 →ₗ[ℂ] ℂ := by
  let T := integratedLinearMap ν hσ.1 (integratedKernel_isIntegratedOperator ν σ hσ.1)
  have ht (f : SmoothCompactKernel K 2) : IsTraceClass (T f) := by
    obtain ⟨B, hB, htB⟩ := archimedeanUnitaryTraceClass K 2 ν X σ hσ f
    have he : B = T f := ContinuousLinearMap.ext fun x => hB x
    exact he ▸ htB
  refine { toFun := fun f => operatorTrace (T f), map_add' := ?_, map_smul' := ?_ }
  · intro f g
    rw [map_add, operatorTrace_add _ _ (ht f) (ht g)]
  · intro c f
    rw [map_smul, operatorTrace_smul c _ (ht f)]
    rfl

section Cover

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {A : Type} [Group A] [Fintype A] (j : A →* G) (ε : A →* ℂˣ)
  {U : Subgroup G} (π : IrreducibleUnitaryHilbertRepresentation.{0,0} G U)

local notation "I" => 𝓘(ℝ, E)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [Fintype A] in
private theorem genuine_of_test_trace (hj : j.range ≤ Subgroup.center G)
    (b : ManifoldTestFunction I G) (hb : ∀ a x, b.val (j a * x) = (ε a : ℂ)⁻¹ * b.val x)
    (hn : operatorTrace (π.integratedAction I μ b) ≠ 0) :
    ∀ a v, π.action (j a) v = (ε a : ℂ) • v := by
  intro a
  let T := integratedManifoldTestAction I π.action π.continuous_action μ
  have ht : leftTranslateManifoldTest I (j a) b = (ε a : ℂ) • b := by
    apply Subtype.ext
    funext x
    rw [leftTranslateManifoldTest_apply, ← map_inv, hb, map_inv, Units.val_inv_eq_inv_val, inv_inv]
    rfl
  have he : (π.action (j a)).comp (T b) = (ε a : ℂ) • T b := by
    rw [← integratedManifoldTestAction_leftTranslate, ht, map_smul]
  let D := π.action (j a) - (ε a : ℂ) • ContinuousLinearMap.id ℂ π.Space
  have hD (v : π.Space) : v ∈ D.ker ↔ π.action (j a) v = (ε a : ℂ) • v := by
    change π.action (j a) v - (ε a : ℂ) • v = 0 ↔ _
    exact sub_eq_zero
  have hi (g : G) (v : π.Space) (hv : v ∈ D.ker) : π.action g v ∈ D.ker := by
    have hc := Subgroup.mem_center_iff.mp (hj (show j a ∈ j.range from ⟨a, rfl⟩)) g
    apply (hD _).mpr
    calc
      _ = π.action (j a * g) v := by rw [map_mul]; rfl
      _ = π.action g (π.action (j a) v) := by rw [← hc, map_mul]; rfl
      _ = _ := by rw [(hD v).mp hv, map_smul]
  rcases π.irreducible.2 D.ker D.isClosed_ker hi with h | h
  · exfalso
    apply hn
    have hz : π.integratedAction I μ b = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      have hv := (hD (T b v)).mpr (DFunLike.congr_fun he v)
      rw [h, Submodule.mem_bot] at hv
      exact hv
    rw [hz, operatorTrace_zero]
  · exact fun v => (hD v).mp (h.symm ▸ Submodule.mem_top)

end Cover

/-- The character ratio on matched tests is constant and the projected
correlation produces the positive trace factor. -/
theorem kpArchMatchedCharacter : KPArchMatchedCharacterStatement := by
  intro E _ _ _ G _ _ _ _ _ _ _ _ _ _ _ μ _ A _ _ j ε hj U _ π
    K _ _ _ _ ν _ X _ _ _ σ hσ M t q hb hnorm hne
  obtain ⟨p, hp, hn⟩ := hne
  have hn' : q p.1 ≠ 0 := norm_ne_zero_iff.mp ((hnorm p hp) ▸ norm_ne_zero_iff.mpr hn)
  have hg := genuine_of_test_trace μ j ε π hj p.1 (hb p hp) hn'
  have ht := π.isTraceClass_integratedAction_of_finiteComponents 𝓘(ℝ, E) μ
  have ph := phase_of_pair_norm (B := ManifoldTestFunction 𝓘(ℝ, E) G)
    (F := SmoothCompactKernel K 2) M (π.characterTraceLinear 𝓘(ℝ, E) μ ht)
    (ordinaryCharacter ν σ hσ) hnorm hp hn
  refine ⟨hg, ph, π.Space, inferInstance, inferInstance, inferInstance,
    π.action, π.continuous_action,
    π.unitary, π.irreducible, ?_⟩
  intro s
  have h := (kpArchTestSquare_spec μ j ε s).2.2 π.action π.continuous_action π.unitary hg
  let T := integratedManifoldTestAction 𝓘(ℝ, E) π.action π.continuous_action μ
  have hT (b : ManifoldTestFunction 𝓘(ℝ, E) G) : T b = π.integratedAction 𝓘(ℝ, E) μ b :=
    ContinuousLinearMap.ext fun _ => rfl
  change T (kpArchTestSquare μ j ε s) = (T s).adjoint ∘L T s at h
  change IsTraceClass ((T s).adjoint ∘L T s) ∧ _ = operatorTrace ((T s).adjoint ∘L T s)
  rw [← h, hT]
  exact ⟨ht _, rfl⟩

end Langlands.KazhdanPatterson
