import Langlands.Representation.RealReductive.InducedTraceHolomorphyStatement
import Langlands.Representation.RealReductive.InducedExponentCoefficients
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.InducedTraceSplitTransfer

/-! # Entire traces of normalized induction -/

noncomputable section

set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.Archimedean Langlands.Analysis.OperatorIdeals MeasureTheory
open scoped Manifold ContDiff CompactlySupported

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace InducedTrace

private def fullEquiv : (⊤ : Subgroup G) ≃ₜ* G where
  toMulEquiv := Subgroup.topEquiv
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

variable [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]

omit [IsTopologicalGroup G] in
private theorem trace_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (π : G →* (E →L[ℂ] E)) (hc : IsContinuousRepresentation π)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure (⊤ : Subgroup G))
    [IsFiniteMeasureOnCompacts (μ.map fullEquiv)] (f : C_c(G, ℂ))
    (ht : IsTraceClass (integratedCompactSupportAction π hc (μ.map fullEquiv) f)) :
    HasTraceOn π (⊤ : Subgroup G) μ f
      (operatorTrace (integratedCompactSupportAction π hc (μ.map fullEquiv) f)) := by
  refine ⟨_, ht, rfl, fun x => ?_⟩
  have he := (fullEquiv (G := G)).toHomeomorph.measurableEmbedding
  exact ⟨he.integrable_map_iff.mp (integrable_compactSupport_action π hc (μ.map fullEquiv) f x),
    he.integral_map (μ := μ) (fun g => f g • π g x)⟩

private theorem ordinary (hR : R.IsInnerType) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (hirr : σ.IsIrreducible)
    (hu : σ.IsUnitary) (μ : Measure (⊤ : Subgroup G)) (hμ : μ.IsHaarMeasure)
    (f : G → ℂ) (hf : letI := moduleNormedRing 𝔸
      letI := moduleNormedAlgebra 𝔸
      letI := R.expChartedSpace
      ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) (hfc : HasCompactSupport f) :
    ∃ t : P.ComplexDual → ℂ, Differentiable ℂ t ∧
      ∀ ν, HasTraceOn (P.normalizedInductionRep σ ν) (⊤ : Subgroup G) μ f (t ν) := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : (μ.map fullEquiv).IsHaarMeasure := fullEquiv.isHaarMeasure_map μ
  let F : GlobalTestFunction R := ⟨f, hf, hfc⟩
  have h := common_trace P σ hR hirr hu (μ.map fullEquiv) F
  refine ⟨_, h.2, fun ν => ?_⟩
  have ht := trace_top (action P σ ν) (continuous_action P σ ν) μ (globalTestWeight R F) (h.1 ν)
  exact HasTraceOn.of_linearIsometryEquiv (identify P σ ν)
    (fun g x => (identify P σ ν).apply_symm_apply
      (P.normalizedInductionRep σ ν g (identify P σ ν x))) ht

end InducedTrace

/-- Entire dependence of the traces of normalized induction, both on the full
exponent space and on the affine family with prescribed split character. -/
theorem inducedTraceHolomorphy
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] :
    InducedTraceHolomorphyStatement.{u, v, w} R := by
  intro hR P σ hirr hu
  have h := InducedTrace.ordinary R hR P σ hirr hu
  exact ⟨h, inducedTraceSplitTransfer R hR P σ h⟩

end Langlands.RealReductive
