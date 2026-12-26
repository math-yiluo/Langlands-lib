import Langlands.Endoscopy.Archimedean.OmegaCharacter
import Langlands.Representation.RealReductive.GlobalCharacterTraceClass
import Langlands.Representation.RealReductive.SphericalXiReflection
import Langlands.Representation.Archimedean.HarishChandraCharacterDistribution

/-! # Construction of the twisted distribution character -/

noncomputable section

open MeasureTheory Set TopologicalSpace
open Langlands.RealReductive Langlands.Archimedean
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped Manifold ContDiff Distributions

namespace Langlands.Endoscopy.Archimedean

universe u v w d

namespace OmegaRepresentation

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
  {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) {B : TwistedSpace G X} {χ : G →* ℂ}

/-- Express a twisted test in the chart based at `δ`. -/
def inChart (δ : X) : tests R B →ₗ[ℂ] GlobalTestFunction R where
  toFun f := ⟨fun g => f.val (B.left g δ), f.property δ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (π : OmegaRepresentation.{u,v,w} B χ)

/-- The ordinary integrated action followed on the input side by the twist. -/
def chartAction (δ : X) :
    GlobalTestFunction R →ₗ[ℂ] (π.ordinary.Space →L[ℂ] π.ordinary.Space) :=
  ((π.op δ).precomp π.ordinary.Space).toLinearMap.comp
    ((integratedCompactSupportAction π.ordinary.action π.ordinary.continuous_action μ).comp
      (globalTestWeight R))

theorem chartAction_inChart_apply (δ : X) (f : tests R B) (v : π.ordinary.Space) :
    chartAction R μ π δ (inChart R δ f) v =
      ∫ x, f.val (B.left x δ) • π.op (B.left x δ) v ∂μ := by
  simp only [π.left]
  rfl

theorem chartAction_independent (δ ε : X) (f : tests R B) :
    chartAction R μ π δ (inChart R δ f) = chartAction R μ π ε (inChart R ε f) := by
  let := R.secondCountableTopology
  let := R.isMulRightInvariant_haar μ
  obtain ⟨a, rfl⟩ := (B.left_bijective ε).surjective δ
  ext v
  rw [chartAction_inChart_apply, chartAction_inChart_apply]
  simp only [← B.mul_left]
  exact integral_mul_right_eq_self (fun x => f.val (B.left x ε) • π.op (B.left x ε) v) a

variable {C : ℝ} (hC : HasKTypeMultiplicityBound R π.ordinary C)

include hC in
theorem chartAction_traceClass (δ : X) (φ : GlobalTestFunction R) :
    IsTraceClass (chartAction R μ π δ φ) :=
  isTraceClass_precomp _ (π.op δ) (isTraceClass_integrated_globalTest R π.ordinary hC μ φ)

/-- In one chart, take the trace after integrating against the group test. -/
def chartCharacter (δ : X) : GlobalTestFunction R →ₗ[ℂ] ℂ where
  toFun φ := operatorTrace (chartAction R μ π δ φ)
  map_add' φ ψ := by
    rw [map_add]
    exact operatorTrace_add _ _ (chartAction_traceClass R μ π hC δ φ)
      (chartAction_traceClass R μ π hC δ ψ)
  map_smul' z φ := by
    rw [map_smul]
    exact operatorTrace_smul z _ (chartAction_traceClass R μ π hC δ φ)

theorem hasTrace_chartCharacter (δ : X) (f : tests R B) :
    π.HasTrace δ μ f.val (chartCharacter R μ π hC δ (inChart R δ f)) := by
  let φ := inChart R δ f
  refine ⟨_, chartAction_traceClass R μ π hC δ φ, rfl, fun v => ?_⟩
  let e : (⊤ : Subgroup G) ≃ᵐ G := MeasurableEquiv.Set.univ G
  have hcomap : μ.comap (Subtype.val : (⊤ : Subgroup G) → G) = μ.map e.symm :=
    e.map_symm.symm
  have he : MeasurePreserving e (μ.comap Subtype.val) μ :=
    ⟨e.measurable, by rw [hcomap]; exact e.symm.map_symm_map⟩
  refine ⟨he.integrable_comp_of_integrable (integrable_compactSupport_action
    π.ordinary.action π.ordinary.continuous_action μ (globalTestWeight R φ) (π.op δ v)), ?_⟩
  rw [hcomap, integral_map_equiv e.symm]
  rfl

open private Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation.bound_operatorTrace_onCompactTests
  from Langlands.Representation.Archimedean.HarishChandraCharacterDistribution

/-- Fixed compact coordinate supports suffice for continuity. The operator
norm estimate is for the ordinary action, before precomposition by the twist. -/
theorem chartCharacter_isDistribution (δ : X) :
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    let := R.lieGroup ∞
    let := R.t2Space
    let := R.secondCountableTopology
    ManifoldTestFunction.IsDistribution (I := 𝓘(ℝ, R.lieAlgebra)) (M := G)
      (chartCharacter R μ π hC δ) := by
  intro _ _ _ _ _ _
  let I := 𝓘(ℝ, R.lieAlgebra)
  intro x L hL hTarget
  let K : Compacts R.lieAlgebra := ⟨L, hL⟩
  let e := extChartAt I x
  let S := e.symm '' L
  have hS : IsCompact S := ManifoldTestFunction.isCompact_chartTestSupport I x K hTarget
  let extend : 𝓓_{K}(R.lieAlgebra, ℂ) →ₗ[ℂ] GlobalTestFunction R :=
    ManifoldTestFunction.ofChartTest I x K hTarget
  let A := integratedCompactSupportAction π.ordinary.action π.ordinary.continuous_action μ
  let T : 𝓓_{K}(R.lieAlgebra, ℂ) →L[ℂ] (π.ordinary.Space →L[ℂ] π.ordinary.Space) :=
    { toLinearMap := A.comp ((globalTestWeight R).comp extend)
      cont := by
        obtain ⟨b, hb, hbound⟩ := exists_nonneg_opNorm_bound_on_compact
          π.ordinary.action π.ordinary.continuous_action hS
        refine (ContDiffMapSupportedIn.withSeminorms ℂ R.lieAlgebra ℂ ⊤ K)
          |>.continuous_normedSpace_rng (π.ordinary.Space →L[ℂ] π.ordinary.Space) _ ?_
        refine ⟨{0}, ⟨μ.real S * b, mul_nonneg ENNReal.toReal_nonneg hb⟩, ?_⟩
        rw [Finset.sup_singleton]
        intro φ
        let q := ContDiffMapSupportedIn.seminorm ℂ R.lieAlgebra ℂ ⊤ K 0 φ
        let w := globalTestWeight R (extend φ)
        have hw : tsupport w ⊆ S :=
          ManifoldTestFunction.tsupport_ofChartTest_subset I x K hTarget φ
        have hi : (∫ g, ‖w g‖ ∂μ) ≤ μ.real S * q := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (f := fun g => ‖w g‖)
            (fun g hg => by rw [image_eq_zero_of_notMem_tsupport (fun h => hg (hw h)), norm_zero]),
            ← Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), mul_comm]
          apply norm_setIntegral_le_of_norm_le_const hS.measure_lt_top
          rintro _ ⟨y, hy, rfl⟩
          rw [norm_norm]
          change ‖(ManifoldTestFunction.ofChartTest I x K hTarget φ : G → ℂ) (e.symm y)‖ ≤ q
          rw [ManifoldTestFunction.ofChartTest_apply, indicator_of_mem (e.map_target (hTarget hy))]
          exact ContDiffMapSupportedIn.norm_apply_le_seminorm ℂ
        change ‖A w‖ ≤ μ.real S * b * q
        exact (norm_integratedCompactSupportAction_le π.ordinary.action
          π.ordinary.continuous_action μ w hw hb hbound).trans
            ((mul_le_mul_of_nonneg_right hi hb).trans_eq (mul_right_comm _ _ _)) }
  let U := ((π.op δ).precomp π.ordinary.Space).comp T
  have hU (φ : 𝓓_{K}(R.lieAlgebra, ℂ)) : IsTraceClass (U φ) :=
    chartAction_traceClass R μ π hC δ (extend φ)
  obtain ⟨N, c, hc, hb⟩ :=
    Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation.bound_operatorTrace_onCompactTests U hU
  refine ⟨N, c, hc, fun f hf => ?_⟩
  let φ := ManifoldTestFunction.toChartTest I x K hTarget f hf
  have heq : extend φ = f :=
    ManifoldTestFunction.ofChartTest_toChartTest I x K hTarget f hf
  have h : ‖chartCharacter R μ π hC δ (extend φ)‖ ≤
      c * ∑ j ∈ Finset.range (N + 1), N[ℂ]_{K, j} φ := hb φ
  rw [heq] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hc)
  exact ManifoldTestFunction.seminorm_toChartTest_le I x K hTarget f hf j

/-- Pullback by `γ ↦ g⁻¹ γ g` is a left translation after changing the base point. -/
def conjTest (g : G) (f : tests R B) : tests R B := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  refine ⟨fun γ => f.val (B.conj g γ), fun δ => ?_⟩
  let φ := inChart R (B.right δ g) f
  have he : (fun x => f.val (B.conj g (B.left x δ))) = φ.val ∘ (g⁻¹ * ·) := by
    funext x
    change f.val (B.right (B.left g⁻¹ (B.left x δ)) g) =
      f.val (B.left (g⁻¹ * x) (B.right δ g))
    rw [← B.mul_left, B.commute]
  rw [he]
  have hs : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ φ.val := φ.property.1
  exact ⟨hs.comp contMDiff_mul_left, φ.property.2.comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩

theorem chartAction_conjTest (g : G) (f : tests R B) (δ : X) :
    chartAction R μ π (B.right δ g⁻¹) (inChart R (B.right δ g⁻¹) (conjTest R g f)) =
      χ g⁻¹ • (((π.ordinary.action g).comp (chartAction R μ π δ (inChart R δ f))).comp
        (π.ordinary.action g⁻¹)) := by
  let := R.secondCountableTopology
  ext v
  let F (x : G) := f.val (B.left x δ) • π.ordinary.action x (π.op δ (π.ordinary.action g⁻¹ v))
  have hF : Integrable F μ := integrable_compactSupport_action π.ordinary.action
    π.ordinary.continuous_action μ (globalTestWeight R (inChart R δ f))
      (π.op δ (π.ordinary.action g⁻¹ v))
  change (∫ x, f.val (B.conj g (B.left x (B.right δ g⁻¹))) •
    π.ordinary.action x (π.op (B.right δ g⁻¹) v) ∂μ) =
      χ g⁻¹ • π.ordinary.action g (∫ x, F x ∂μ)
  rw [← (π.ordinary.action g).integral_comp_comm hF, ← integral_smul,
    ← integral_mul_left_eq_self (μ := μ) (fun x => f.val (B.conj g (B.left x (B.right δ g⁻¹))) •
      π.ordinary.action x (π.op (B.right δ g⁻¹) v)) g]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  have he : B.conj g (B.left (g * x) (B.right δ g⁻¹)) = B.left x δ := by
    rw [TwistedSpace.conj, ← B.mul_left, inv_mul_cancel_left, B.commute, ← B.right_mul,
      inv_mul_cancel, B.right_one]
  rw [he, π.right, map_mul, map_smul, smul_comm]
  simp only [F, map_smul]
  rfl

theorem chartCharacter_conjTest (g : G) (f : tests R B) (δ : X) :
    chartCharacter R μ π hC δ (inChart R δ (conjTest R g f)) =
      χ g⁻¹ * chartCharacter R μ π hC δ (inChart R δ f) := by
  let T := chartAction R μ π δ (inChart R δ f)
  have h := operatorTraceCyclicity _ _ T (π.ordinary.action g) (π.ordinary.action g⁻¹)
    (chartAction_traceClass R μ π hC δ (inChart R δ f))
  have hid : (π.ordinary.action g⁻¹).comp (π.ordinary.action g) =
      ContinuousLinearMap.id ℂ π.ordinary.Space := by
    change π.ordinary.action g⁻¹ * π.ordinary.action g = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  change operatorTrace (chartAction R μ π δ (inChart R δ (conjTest R g f))) =
    χ g⁻¹ * operatorTrace T
  rw [chartAction_independent R μ π δ (B.right δ g⁻¹), chartAction_conjTest,
    operatorTrace_smul _ _ h.1, h.2.2, hid, ContinuousLinearMap.comp_id]

end OmegaRepresentation

open OmegaRepresentation in
theorem omegaCharacter : OmegaCharacterStatement.{u,v,w,d} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R _ _ μ _ X B χ π C hC
  obtain ⟨δ⟩ := B.nonempty
  let D := (chartCharacter R μ π hC δ).comp (inChart (B := B) R δ)
  have he (ε : X) (f : tests R B) : D f = chartCharacter R μ π hC ε (inChart R ε f) :=
    congrArg operatorTrace (chartAction_independent R μ π δ ε f)
  refine ⟨D, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro ε f
    rw [he ε]
    exact hasTrace_chartCharacter R μ π hC ε f
  · unfold IsTestDistribution
    intro _ _ _ _ _ _ ε
    exact ⟨chartCharacter R μ π hC ε, chartCharacter_isDistribution R μ π hC ε, he ε⟩
  · intro g f
    exact ⟨conjTest R g f, fun _ => rfl, chartCharacter_conjTest R μ π hC g f δ⟩
  · intro D' hD'
    ext f
    obtain ⟨T, _, hT, h⟩ := hD'.1 δ f
    obtain ⟨S, _, hS, k⟩ := hasTrace_chartCharacter R μ π hC δ f
    have hTS : T = S := ContinuousLinearMap.ext fun x => (h x).2.trans (k x).2.symm
    exact hT.symm.trans ((congrArg operatorTrace hTS).trans hS)

end Langlands.Endoscopy.Archimedean
