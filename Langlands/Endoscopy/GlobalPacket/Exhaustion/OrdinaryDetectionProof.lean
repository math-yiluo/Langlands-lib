import Langlands.Endoscopy.GlobalPacket.Exhaustion.OrdinaryDetection
import Langlands.Representation.Unitary.IntegratedKernelLocalApproximation
import Langlands.TraceFormula.TwistedDiscrete.IsotypicDecompositionProof

/-! # Exhaustion of the discrete subspace by ordinary trace comparison -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

open MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration Langlands.GroupScheme
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

universe u v w h

variable {G : Type*} {H : Type h} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem ApproximatesLocalKernels.approximate [TopologicalSpace G] [MeasurableSpace G]
    {m : Measure G} {P J : Type*} {V : J → Finset P} {f : J → G → ℂ}
    (ha : ApproximatesLocalKernels m V f) (hf : ∀ j, Integrable (f j) m)
    (π : G →* (H →L[ℂ] H)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    (hm : ∀ x, AEStronglyMeasurable (fun g => π g x) m)
    (x : H) (hc : Continuous fun g => π g x) (S : Finset P) (ε : ℝ) (hε : 0 < ε) :
    ∃ j, S ⊆ V j ∧ ‖x - integratedIsometricAction m π hn hm (f j) (hf j) x‖ < ε := by
  let U := {g : G | ‖π g x - x‖ < ε / 2}
  have hu : IsOpen U := isOpen_lt (hc.sub continuous_const).norm continuous_const
  have h1 : (1 : G) ∈ U := by
    change ‖π 1 x - x‖ < ε / 2
    simpa using half_pos hε
  obtain ⟨j, hj, g, hg, hpos, hmass, hsupp, hdist⟩ :=
    ha S U hu h1 (ε / 2 / (‖x‖ + 1)) (by positivity)
  refine ⟨j, hj, ?_⟩
  let b : G → ℂ := fun t => (g t : ℂ)
  have hb : Integrable b m := hg.ofReal
  let F := integratedIsometricAction m π hn hm (f j) (hf j) x
  let B := integratedIsometricAction m π hn hm b hb x
  have hB : ‖B - x‖ ≤ ε / 2 :=
    integratedIsometricAction_sub_le_of_nonnegative m π hn hm g hg hpos hmass x _
      fun t ht => le_of_lt (hsupp ht)
  have he : F - B = integratedIsometricActionLinear m π hn hm (f j - b) ((hf j).sub hb) x := by
    change (∫ t, f j t • π t x ∂m) - (∫ t, b t • π t x ∂m) = ∫ t, (f j - b) t • π t x ∂m
    rw [← integral_sub (isometricActionIntegrand_integrable m π hn hm (f j) (hf j) x)
      (isometricActionIntegrand_integrable m π hn hm b hb x)]
    simp only [Pi.sub_apply, sub_smul]
  have hF : ‖F - B‖ < ε / 2 := by
    rw [he]
    refine lt_of_le_of_lt (integratedIsometricActionLinear_bound m π hn hm _ _ x) ?_
    have hd := (lt_div_iff₀ (by positivity : 0 < ‖x‖ + 1)).mp hdist
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (integral_nonneg fun _ => norm_nonneg _)) hd
  change ‖x - F‖ < ε
  rw [norm_sub_rev, ← sub_add_sub_cancel F B x]
  exact lt_of_le_of_lt (norm_add_le _ _) ((add_lt_add_of_lt_of_le hF hB).trans_eq (add_halves ε))

private theorem approximate_action [TopologicalSpace G] [MeasurableSpace G]
    {m : Measure G} {P J : Type*} {V : J → Finset P} {f : J → G → ℂ}
    (ha : ApproximatesLocalKernels m V f) (hf : ∀ j, Integrable (f j) m)
    (ρ : Representation ℂ G H) (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) m)
    (x : H) (hc : Continuous fun g => ρ g x) (S : Finset P) (ε : ℝ) (hε : 0 < ε) :
    ∃ j, S ⊆ V j ∧ ‖x - SelectedTrace.action ρ hn m hm (f j) (hf j) x‖ < ε :=
  ha.approximate hf (boundedAction ρ hn) hn hm x hc S ε hε

private theorem exhaust_selected {P : Type*} {J : Type u} {R : J → Type v}
    {I : ∀ j, R j → Type w} {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hd : GroupedDetectionStatement.{h,max u v,w})
    (V : J → Finset P) (A : J → H →L[ℂ] H)
    (S : ∀ j r, I j r → Set (isotypicParts ρ hρ))
    (W : ∀ j r i, Submodule ℂ (SelectedTrace.space (S j r i))) [∀ j r i, CompleteSpace (W j r i)]
    (z : ∀ j, R j → ℂ)
    (ha : ∀ (x : H) (s : Finset P) (ε : ℝ), 0 < ε → ∃ j, s ⊆ V j ∧ ‖x - A j x‖ < ε)
    (hsq : ∀ j, ∃ T : H →L[ℂ] H, A j = star T * T)
    (hc : ∀ E : isotypicParts ρ hρ, ∃ s, ∀ j, s ⊆ V j → ∃ r i, E ∈ S j r i)
    (htr : ∀ j r i, IsTraceClass (summandCompression (SelectedTrace.space (S j r i)) (A j)))
    (hs : ∀ j r, HasSum (fun i : I j r => operatorTrace
      (summandCompression (SelectedTrace.space (S j r i)) (A j))) (z j r))
    (hw : ∀ j r, HasSum (fun i : I j r => operatorTrace (E := W j r i)
      (orthogonalCompression (W j r i)
        (summandCompression (SelectedTrace.space (S j r i)) (A j)))) (z j r)) :
    discretePart ρ =
      (⨆ j, ⨆ r, ⨆ i, (W j r i).map (SelectedTrace.space (S j r i)).subtype).topologicalClosure := by
  choose T hT using hsq
  let E (p : Σ j, R j) (i : I p.1 p.2) := SelectedTrace.space (S p.1 p.2 i)
  let B := ⨆ j, ⨆ r, ⨆ i, (W j r i).map (SelectedTrace.space (S j r i)).subtype
  have grouped := hd (H := H) (J := Σ j, R j) (I := fun p => I p.1 p.2)
    E (fun p => W p.1 p.2) (fun p => T p.1) (fun p => z p.1 p.2)
  have detect := grouped
    (by rintro ⟨j, r⟩ i; simp only [← hT]; exact htr j r i)
    (by rintro ⟨j, r⟩; simp only [← hT]; exact hs j r)
    (by rintro ⟨j, r⟩; simp only [← hT]; exact hw j r)
  have sub (p : Σ j, R j) (i : I p.1 p.2) (x : E p i) (hx : x ∈ W p.1 p.2 i) :
      x.val ∈ B.topologicalClosure := by
    apply B.le_topologicalClosure
    refine (le_iSup_of_le p.1 (le_iSup_of_le p.2 (le_iSup_of_le i le_rfl)) :
      (W p.1 p.2 i).map (E p i).subtype ≤ B) ?_
    exact ⟨x, hx, rfl⟩
  rw [← topologicalClosure_sSup_isotypicParts hρ]
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (sSup_le ?_) B.isClosed_topologicalClosure
    intro Q hQ x hx
    obtain ⟨s, h⟩ := hc ⟨Q, hQ⟩
    apply detect.2 _ B.isClosed_topologicalClosure sub x
    intro ε hε
    obtain ⟨j, hj, he⟩ := ha x s ε hε
    obtain ⟨r, i, hi⟩ := h j hj
    refine ⟨⟨j, r⟩, i, ?_, hT j ▸ he⟩
    apply Submodule.le_topologicalClosure
    exact (le_iSup (fun e : S j r i => e.val.val) ⟨⟨Q, hQ⟩, hi⟩) hx
  · refine Submodule.topologicalClosure_minimal _ (iSup_le fun j => iSup_le fun r =>
      iSup_le fun i => ?_) (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨x, -, rfl⟩
    exact (Submodule.topologicalClosure_mono
      (iSup_le fun e : S j r i => le_sSup e.val.property)) x.property

theorem ordinaryDetection : OrdinaryDetectionStatement.{u,v,w} := by
  intro hd F _ _ G _ _ hG D σ L J d hsmooth V f hf R I a W hW z ha hsq hc hs hw
  have apply_grouped := @exhaust_selected (AdelicGroupPoints F G) (Lp ℂ 2 (canonicalMeasure F G))
    inferInstance inferInstance inferInstance inferInstance (FinitePlace F) J R I
    (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
    (norm_canonicalL2RightAction hG) hd V
    (fun j => canonicalIntegratedAction F G hG (f j) (hf j).integrable)
    (fun j r i => levelSelectedParts hG (hsmooth j) (a j r i).ν L (V j) (a j r i).c)
    W hW z
  refine apply_grouped ?_ hsq hc (fun j r i => (hf j).traceClass hG (a j r i).ν (a j r i).c) hs hw
  intro x s ε hε
  obtain ⟨j, hj, he⟩ := approximate_action ha (fun j => (hf j).integrable)
    (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
    (norm_canonicalL2RightAction hG) (CanonicalSelectedTrace.orbit hG) x
    (continuous_canonicalL2RightAction_orbit hG x) s ε hε
  refine ⟨j, hj, ?_⟩
  rw [← CanonicalSelectedTrace.action_eq]
  exact he

end Langlands.Endoscopy.GlobalPacket.Exhaustion
