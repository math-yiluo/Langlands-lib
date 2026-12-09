import Langlands.Representation.RealReductive.GlobalCharacterTraceClass
import Langlands.Analysis.ManifoldChartTests
import Langlands.Analysis.CompactTestCompleteness
import Langlands.Analysis.OperatorTraceProof
import Mathlib.Analysis.LocallyConvex.Barrelled

noncomputable section

open Function MeasureTheory Set Filter TopologicalSpace Bornology
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.LinearLieGroup
open scoped BigOperators CompactlySupported ContDiff Distributions Manifold Topology

set_option autoImplicit false

namespace Langlands.RealReductive

open private Langlands.RealReductive.globalTraceValue from
  Langlands.Representation.RealReductive.Character

private theorem continuous_trace_on_compactTests {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : Compacts E) (T : 𝓓_{L}(E, ℂ) →L[ℂ] (H →L[ℂ] H))
    (hT : ∀ φ, IsTraceClass (T φ)) :
    Continuous (fun φ => operatorTrace (T φ)) := by
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  let : BaireSpace 𝓓_{L}(E, ℂ) := baireSpace_compactSmoothTests L
  let d (i : ι) : 𝓓_{L}(E, ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ (b i)).comp ((ContinuousLinearMap.apply ℂ H (b i)).comp T)
  let p (s : Finset ι) : 𝓓_{L}(E, ℂ) →L[ℂ] ℂ := ∑ i ∈ s, d i
  have hp (s : Finset ι) (φ : 𝓓_{L}(E, ℂ)) :
      p s φ = ∑ i ∈ s, d i φ := by simp [p]
  have hs (φ : 𝓓_{L}(E, ℂ)) :
      Summable (fun i : ι => ‖d i φ‖) ∧ operatorTrace (T φ) = ∑' i : ι, d i φ :=
    operatorTraceBasis H (T φ) ι b (hT φ)
  have hBound (φ : 𝓓_{L}(E, ℂ)) : IsVonNBounded ℂ (range (fun s : Finset ι => p s φ)) := by
    apply NormedSpace.isVonNBounded_of_isBounded
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨∑' i : ι, ‖d i φ‖, ?_⟩
    rintro _ ⟨s, rfl⟩
    change ‖p s φ‖ ≤ _
    rw [hp]
    exact (norm_sum_le _ _).trans ((hs φ).1.sum_le_tsum s (fun i _ => norm_nonneg (d i φ)))
  have hlim : Tendsto (fun s φ => p s φ) atTop (𝓝 fun φ => operatorTrace (T φ)) := by
    rw [tendsto_pi_nhds]
    intro φ
    simpa only [hp, (hs φ).2, HasSum, SummationFilter.unconditional_filter]
      using (hs φ).1.of_norm.hasSum
  exact hlim.continuous_of_equicontinuous
    (PolynormableSpace.banach_steinhaus (𝓕 := p) hBound).equicontinuous

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation G)
  (μ : Measure G) [μ.IsHaarMeasure]

private def globalIntegratedOperator :
    GlobalTestFunction R →ₗ[ℂ] (π.Space →L[ℂ] π.Space) :=
  (integratedCompactSupportAction π.action π.continuous_action μ).comp (globalTestWeight R)

private theorem hasGlobalTrace_iff (f : GlobalTestFunction R) (c : ℂ) :
    HasGlobalTrace π μ f.val c ↔
      IsTraceClass (globalIntegratedOperator R π μ f) ∧
        operatorTrace (globalIntegratedOperator R π μ f) = c := by
  let e : (⊤ : Subgroup G) ≃ᵐ G := MeasurableEquiv.Set.univ G
  have hcomap : μ.comap (Subtype.val : (⊤ : Subgroup G) → G) = μ.map e.symm :=
    e.map_symm.symm
  have he : MeasurePreserving e (μ.comap Subtype.val) μ :=
    ⟨e.measurable, by rw [hcomap]; exact e.symm.map_symm_map⟩
  have hIntegral : HasIntegratedOperator π.action (⊤ : Subgroup G)
      (μ.comap Subtype.val) f.val (globalIntegratedOperator R π μ f) := by
    intro x
    refine ⟨he.integrable_comp_of_integrable
      (integrable_compactSupport_action π.action π.continuous_action μ (globalTestWeight R f) x),
      ?_⟩
    change (∫ g, f.val g • π.action g x ∂μ) =
      ∫ h : (⊤ : Subgroup G), f.val h • π.action h x ∂(μ.comap Subtype.val)
    rw [hcomap, integral_map_equiv e.symm]
    rfl
  constructor
  · rintro ⟨T, hT, hc, h⟩
    have hEq : T = globalIntegratedOperator R π μ f :=
      ContinuousLinearMap.ext fun x => (h x).2.trans (hIntegral x).2.symm
    exact hEq ▸ ⟨hT, hc⟩
  · rintro ⟨hT, hc⟩
    exact ⟨globalIntegratedOperator R π μ f, hT, hc, hIntegral⟩

private theorem globalTraceValue_eq (C : ℝ) (hC : HasKTypeMultiplicityBound R π C)
    (f : GlobalTestFunction R) :
    Langlands.RealReductive.globalTraceValue π μ f.val =
      operatorTrace (globalIntegratedOperator R π μ f) := by
  classical
  have hT : IsTraceClass (globalIntegratedOperator R π μ f) :=
    isTraceClass_integrated_globalTest R π hC μ f
  have h : ∃ c, HasGlobalTrace π μ f.val c :=
    ⟨_, (hasGlobalTrace_iff R π μ f _).mpr ⟨hT, rfl⟩⟩
  rw [Langlands.RealReductive.globalTraceValue, dite_eq_left h]
  exact ((hasGlobalTrace_iff R π μ f _).mp (Classical.choose_spec h)).2.symm

private def globalCharacterLinear (C : ℝ) (hC : HasKTypeMultiplicityBound R π C) :
    GlobalTestFunction R →ₗ[ℂ] ℂ where
  toFun := character π μ
  map_add' f f' := by
    unfold character
    simp only [globalTraceValue_eq R π μ C hC, map_add]
    exact operatorTrace_add _ _
      (isTraceClass_integrated_globalTest R π hC μ f)
      (isTraceClass_integrated_globalTest R π hC μ f')
  map_smul' c f := by
    unfold character
    simp only [globalTraceValue_eq R π μ C hC, map_smul]
    exact operatorTrace_smul c _ (isTraceClass_integrated_globalTest R π hC μ f)

private theorem continuous_chartTrace (C : ℝ) (hC : HasKTypeMultiplicityBound R π C) (g : G) :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    Continuous (fun φ : 𝓓(⟨(R.expChart g).target, (R.expChart g).open_target⟩, ℂ) =>
      Langlands.RealReductive.globalTraceValue π μ
        ((R.expChart g).source.indicator (fun x => φ (R.expChart g x)))) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let : T2Space G := R.isEmbedding.t2Space
  let I := 𝓘(ℝ, R.lieAlgebra)
  let e := extChartAt I g
  let Ω : Opens R.lieAlgebra := ⟨(R.expChart g).target, (R.expChart g).open_target⟩
  have htarget : e.target = (Ω : Set R.lieAlgebra) := by
    rw [extChartAt_target]
    change (id ⁻¹' (R.expChart g).target ∩ range id) = (R.expChart g).target
    simp
  let inTarget (L : Compacts R.lieAlgebra) (hL : (L : Set R.lieAlgebra) ⊆ (Ω : Set R.lieAlgebra)) :
      (L : Set R.lieAlgebra) ⊆ e.target := by
    rw [htarget]
    exact hL
  let chartTest (L : Compacts R.lieAlgebra) (hL : (L : Set R.lieAlgebra) ⊆ (Ω : Set R.lieAlgebra)) :
      𝓓_{L}(R.lieAlgebra, ℂ) →ₗ[ℂ] GlobalTestFunction R :=
    ManifoldTestFunction.ofChartTest I g L (inTarget L hL)
  let chartTrace (L : Compacts R.lieAlgebra) (hL : (L : Set R.lieAlgebra) ⊆ (Ω : Set R.lieAlgebra)) :
      𝓓_{L}(R.lieAlgebra, ℂ) →L[ℂ] ℂ := by
    let S := e.symm '' (L : Set R.lieAlgebra)
    have hS : IsCompact S := ManifoldTestFunction.isCompact_chartTestSupport I g L (inTarget L hL)
    let T : 𝓓_{L}(R.lieAlgebra, ℂ) →L[ℂ] (π.Space →L[ℂ] π.Space) :=
      { toLinearMap := (globalIntegratedOperator R π μ).comp (chartTest L hL)
        cont := by
          obtain ⟨B, hB, hπB⟩ :=
            exists_nonneg_opNorm_bound_on_compact π.action π.continuous_action hS
          refine (ContDiffMapSupportedIn.withSeminorms ℂ R.lieAlgebra ℂ ⊤ L)
            |>.continuous_normedSpace_rng (π.Space →L[ℂ] π.Space) _ ?_
          refine ⟨{0}, ⟨μ.real S * B, mul_nonneg ENNReal.toReal_nonneg hB⟩, ?_⟩
          rw [Finset.sup_singleton]
          intro φ
          let q := ContDiffMapSupportedIn.seminorm ℂ R.lieAlgebra ℂ ⊤ L 0 φ
          let w := globalTestWeight R (chartTest L hL φ)
          have hwS : tsupport w ⊆ S :=
            ManifoldTestFunction.tsupport_ofChartTest_subset I g L (inTarget L hL) φ
          have hIntegral : (∫ x, ‖w x‖ ∂μ) ≤ μ.real S * q := by
            calc
              _ ≤ ∫ x, S.indicator (fun _ => q) x ∂μ := by
                apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                  ((integrableOn_const hS.measure_ne_top).integrable_indicator hS.measurableSet)
                refine ae_of_all _ fun x => ?_
                change ‖w x‖ ≤ S.indicator (fun _ => q) x
                by_cases hx : x ∈ S
                · obtain ⟨y, hy, rfl⟩ := hx
                  rw [indicator_of_mem (mem_image_of_mem e.symm hy)]
                  change ‖(ManifoldTestFunction.ofChartTest I g L (inTarget L hL) φ :
                    G → ℂ) (e.symm y)‖ ≤ q
                  rw [ManifoldTestFunction.ofChartTest_apply,
                    indicator_of_mem (e.map_target (inTarget L hL hy))]
                  exact ContDiffMapSupportedIn.norm_apply_le_seminorm ℂ
                · rw [indicator_of_notMem hx,
                    image_eq_zero_of_notMem_tsupport (fun h => hx (hwS h)), norm_zero]
              _ = _ := by
                rw [integral_indicator hS.measurableSet, setIntegral_const, smul_eq_mul]
          change ‖integratedCompactSupportAction π.action π.continuous_action μ w‖ ≤
            (μ.real S * B) * q
          exact (norm_integratedCompactSupportAction_le π.action π.continuous_action μ
            w hwS hB hπB).trans
              ((mul_le_mul_of_nonneg_right hIntegral hB).trans_eq (mul_right_comm _ _ _)) }
    let D := (globalCharacterLinear R π μ C hC).comp (chartTest L hL)
    refine ⟨D, ?_⟩
    apply (continuous_trace_on_compactTests L T
      (fun φ => isTraceClass_integrated_globalTest R π hC μ (chartTest L hL φ))).congr
    intro φ
    exact (globalTraceValue_eq R π μ C hC (chartTest L hL φ)).symm
  let F (φ : 𝓓(Ω, ℂ)) := Langlands.RealReductive.globalTraceValue π μ
    ((R.expChart g).source.indicator (fun x => φ (R.expChart g x)))
  have hF (L : Compacts R.lieAlgebra) (hL : (L : Set R.lieAlgebra) ⊆ (Ω : Set R.lieAlgebra))
      (φ : 𝓓_{L}(R.lieAlgebra, ℂ)) :
      F (TestFunction.ofSupportedIn hL φ) = chartTrace L hL φ := by
    change F (TestFunction.ofSupportedIn hL φ) = character π μ (chartTest L hL φ)
    unfold F character
    apply congrArg (Langlands.RealReductive.globalTraceValue π μ)
    funext x
    change _ = (ManifoldTestFunction.ofChartTest I g L (inTarget L hL) φ : G → ℂ) x
    rw [ManifoldTestFunction.ofChartTest_apply, extChartAt_source]
    rfl
  exact (TestFunction.limitCLM ℂ F chartTrace hF).continuous

universe u v w

/-- The compact-type multiplicity bound yields global and slice traces and a
character distribution. -/
theorem globalCharacter : GlobalCharacterStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR π C _ hC _ _ _ _ μG _ μ₀ _
  let D := globalCharacterLinear R π μG C hC
  refine ⟨⟨inferInstance, ?_, D.map_add, D.map_smul, continuous_chartTrace R π μG C hC⟩, ?_⟩
  · intro f
    exact (hasGlobalTrace_iff R π μG f _).mpr
      ⟨isTraceClass_integrated_globalTest R π hC μG f, (globalTraceValue_eq R π μG C hC f).symm⟩
  · intro χ f
    have hT := isTraceClass_integrated_sliceTest R hR π hC μ₀ f
    exact ⟨hT, fun _ => (hasTraceOn_iff_integratedOperator π μ₀ f _).mpr ⟨hT, rfl⟩⟩

end Langlands.RealReductive
