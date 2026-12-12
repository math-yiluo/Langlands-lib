import Langlands.Analysis.OperatorTraceProof
import Langlands.Representation.Archimedean.CompactSupportIntegratedAction
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.LefschetzDensityTraceComparisonStatement

/-! # Proof of the trace comparison for a compact density -/

noncomputable section

open Langlands.Analysis.OperatorIdeals Langlands.Archimedean MeasureTheory
open scoped CompactlySupported

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

theorem lefschetzDensityTraceComparison : LefschetzDensityTraceComparisonStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R V hadm _ _ μ _ h f hh hf hfcompact I c e htrace hscalar
  have integrated (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
      (ν : Measure H) [IsFiniteMeasureOnCompacts ν] (q : G → ℂ)
      (hq : Continuous (fun x : H => q x)) (hqc : HasCompactSupport (fun x : H => q x)) :
      ∃ T : V.Space →L[ℂ] V.Space, HasIntegratedOperator V.action H ν q T := by
    let ρ := V.action.comp H.subtype
    have hρ : IsContinuousRepresentation ρ :=
      V.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    let φ : C_c(H, ℂ) := ⟨⟨_, hq⟩, hqc⟩
    exact ⟨integratedCompactSupportAction ρ hρ ν φ, fun x =>
      ⟨integrable_compactSupport_action ρ hρ ν φ x,
        integratedCompactSupportAction_apply ρ hρ ν φ x⟩⟩
  obtain ⟨T, hT⟩ := integrated ⊤ μ f (hf.comp continuous_subtype_val)
    (hfcompact.comp_isClosedEmbedding (isClosed_univ.isClosedEmbedding_subtypeVal))
  let : CompactSpace R.maximalCompact := R.compactSpace_maximalCompact
  obtain ⟨S, hS⟩ := integrated R.maximalCompact R.maximalCompactHaar h hh
    (HasCompactSupport.of_compactSpace _)
  have hclosure : (harishChandraSpace R V.toFrechet).topologicalClosure = ⊤ := by
    have hK := topologicalClosure_inf_kFiniteVectors R V.toFrechet ⊤ isClosed_univ
      (fun _ _ _ => trivial)
    rwa [top_inf_eq, ← harishChandraSpace_eq_kFiniteVectors R V.toFrechet hadm] at hK
  have hdense : Dense (harishChandraSpace R V.toFrechet : Set V.toFrechet.Space) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, hclosure, Submodule.top_coe]
  have hTS : T = c • S := by
    apply DFunLike.coe_injective
    apply Continuous.ext_on hdense T.continuous (c • S).continuous
    intro x hx
    exact hscalar T hT ⟨x, hx⟩ (S x)
      (R.isDistributionActionValue_densityOperator V.action hh hS x)
  obtain ⟨A, hA, hAe, hAint⟩ := htrace
  have hcomp (x : V.Space) : S (I x) = A x := (hS (I x)).2.trans (hAint x).2.symm
  refine ⟨c • A, isTraceClass_smul c A hA, (operatorTrace_smul c A hA).trans (congrArg (c * ·) hAe),
    fun x => ⟨(hT (I x)).1, ?_⟩⟩
  calc
    (c • A) x = T (I x) := by
      rw [hTS]
      change c • A x = c • S (I x)
      rw [hcomp x]
    _ = _ := (hT (I x)).2

end Langlands.RealReductive
