import Langlands.Covering.KazhdanPatterson.KPLabelManifoldTestStatement
import Langlands.Covering.KazhdanPatterson.KPJointLevelEvaluationProof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open KPTraceCoverData Langlands.Automorphic Langlands.Archimedean
open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis Langlands.TraceFormula.IsotypicTrace

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local irreducible] IsTraceClass leftModulus operatorTrace

/-- Joint evaluation gives trace class and the outside support needed for
word expansions, including the prescribed action of the centre. -/
theorem kpLabelManifoldTest : KPLabelManifoldTestStatement := by
  intro K _ _ n _ hζ C V hv ν hν Ω B d a B' F R π U ι G _ _ _ _ _ _ _ _ μ _ hn hc Γ σ
    hσ E _ _ M _ J _ _ _ m _ t A hev f T Z
  let := C.topology
  let := C.datum.adelicTopology
  have hu := fun g : Γ => kpLabelAction_inner hν C.ε.val B' d a g.val
  have hcomm : ∀ g b, Commute (σ g) (π b) := fun g b =>
    (kpCommute_archimedean_finite C.datum g.val (C.traceFiniteMap b) g.property
      (C.traceFiniteMap_mem b)).map R
  have hU : ∀ b ∈ U, ∀ v y, Commute (π b) (π (ι v y)) := fun b hb v y =>
    (C.outside_commute V b hb v y).map π
  have hd : ∀ v w, v ≠ w → ∀ x y, Commute (π (ι v x)) (π (ι w y)) := fun v w h x y =>
    (C.traceFiniteInclusion_commute v.val (w := w.val) (fun he => h (Subtype.ext he)) x y).map π
  have hj : F.subtypeL.adjoint ∘L F.subtypeL = 1 := by
    rw [Submodule.adjoint_subtypeL]
    ext1 x
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
  have ht : IsTraceClass T := kpJointLevelEvaluation _ _ G F π ι U μ hn hc hU hd E M J Γ m σ hσ hu
    hcomm t _ ν F.subtypeL hj hev f _ (by simp)
  have hr := kpLabelExtension_range hν C.ε.val B' d a T
  refine ⟨ht, kpLabelExtension_traceClass hν C.ε.val B' d a ht, fun x => (hr x).1,
    fun x => (hr x).2, ?_, ?_, ?_⟩
  · have hF : F ≤ kpCentralEigenspace hν Ω := by
      refine Submodule.topologicalClosure_minimal _ (sSup_le fun X hX => ?_)
        (kpCentralEigenspace_isClosed hν Ω)
      exact fun x hx z => hX.1.2 z x hx
    exact fun x => hF (T (F.orthogonalProjectionOnto x)).property
  · let N := A.adjoint ∘L A
    have hN (b) : Commute N (π b) := PositiveOccurrence.positive m hσ hσ hu hu (π b)
      (fun g y => DFunLike.congr_fun (hcomm g b).symm.eq y) t
    have hfixed (z : F) : T z ∈ fixedSpace π U :=
      kpFiniteTests_fixed π ι U μ hn hc f hU _ (mem_fixedSpace_of_commute
        (fun b => (hN b).eq) ((fixedSpace π U).starProjection_apply_mem z))
    intro w b hb x
    rw [← C.traceFiniteMap_inclusion w.val b]
    exact congrArg Subtype.val (mem_fixedSpace.mp (hfixed (F.orthogonalProjectionOnto x)) _
      (C.outside_mem V w (hv w) hb))
  · intro X hX
    unfold kpDiscreteTraceWeight
    by_cases hcl : IsClosed (X : Set (Lp ℂ 2 ν))
    · rw [dite_eq_left ⟨hX.1, hcl⟩, dite_eq_left ⟨hX, hcl⟩]
    · rw [dite_eq_right (fun h => hcl h.2), dite_eq_right (fun h => hcl h.2)]

end Langlands.KazhdanPatterson
