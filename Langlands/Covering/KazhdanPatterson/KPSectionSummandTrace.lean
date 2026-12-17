import Langlands.Covering.KazhdanPatterson.KPSectionCharacterTransport
import Langlands.Covering.KazhdanPatterson.KPSectionCornerTrace
import Langlands.TraceFormula.IsotypicTrace.RestrictAction
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Traces of varying tests on invariant summands -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
namespace Langlands.KazhdanPatterson.KPArchRadial
open HarmonicAnalysis Hecke Hecke.HeckeAlgebra _root_.MeasureTheory
open Analysis Analysis.OperatorIdeals TraceFormula TraceFormula.RestrictedTensor
open TraceFormula.IsotypicTrace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  {A Y : Type*} [Fintype A] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
  (dg : Measure Y) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : Y →* (H →L[ℂ] H)) (hn : ∀ g w, ‖R g w‖ = ‖w‖) (hc : ∀ w, Continuous fun g => R g w)
  (z : ℂ) (k : ℕ → SchwartzBruhat G → Y → ℂ)

/-- Every choice of the varying factor gives an integrable test and a trace-class
operator on the spectral space, with the same normalization. -/
def HasSectionOperators : Prop :=
  ∀ n a, Continuous (k n a) ∧ HasCompactSupport (k n a) ∧
    ∃ T : H →L[ℂ] H, IsTraceClass T ∧ ∀ w, T w = z • ∫ g, k n a g • R g w ∂dg

variable (W : Submodule ℂ H) [CompleteSpace W] (hw : ∀ g, ∀ v ∈ W, R g v ∈ W)
local notation "P" => restrictAction R W hw

omit [IsTopologicalGroup Y] [T2Space Y] [LocallyCompactSpace Y] [dg.IsMulRightInvariant] in
include hn hc in
theorem section_compression (u : Y → ℂ) (hu : Continuous u) (hs : HasCompactSupport u)
    (T : H →L[ℂ] H) (ht : ∀ w, T w = z • ∫ g, u g • R g w ∂dg) (w : W) :
    summandCompression W T w = z • ∫ g, u g • P g w ∂dg := by
  have hi := isometricActionIntegrand_integrable dg R hn
    (fun v => (hc v).aestronglyMeasurable) u (hu.integrable_of_hasCompactSupport hs) w.val
  change W.orthogonalProjectionOnto (T w) = _
  rw [ht,map_smul,← W.orthogonalProjectionOnto.integral_comp_comm hi]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  dsimp only
  rw [map_smul,show R g w.val = (P g w).val from rfl,W.orthogonalProjectionOnto_mem_subspace_eq_self]

variable {j : G →* Y} (hj : Continuous j) (he : ∀ n, IsSectionExtension A j (k n))
  (ho : HasSectionOperators dg R z k)
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
  (ha : IsAdmissible π) (hi : π.IsIrreducible) (hsep : OccurrencesSeparate (restrictAction R W hw) j π)
  {X : Type*} (f : X → SchwartzBruhat G) (T : X → ℕ → H →L[ℂ] H)
  (ht : ∀ x n w, T x n w = z • ∫ g, k n (f x) g • R g w ∂dg)

include hn hc hj he ho hi hsep ht in
private theorem pair_trace (x y : X) (n : ℕ) :
    ∃ d : ℂ, operatorTrace (summandCompression W (T x n)) = Character.distribution μ π ha (f x) * d ∧
      operatorTrace (summandCompression W (T y n)) = Character.distribution μ π ha (f y) * d := by
  classical
  obtain ⟨K,_,hK,hf⟩ := TestFunction.commonCompactOpenBiInvariance G {f x,f y} ⊤
  obtain ⟨hu,hs,B,hB,hb⟩ := ho n (normalizedIndicator μ K hK)
  have hm (g) (w : W) : ‖P g w‖ = ‖w‖ := hn g w
  have hp (w : W) : Continuous fun g => P g w := (hc w).subtype_mk _
  have htr : IsTraceClass (summandCompression W B) := (operatorTrace_orthogonalCompression_add W B hB).1
  have h (t : X) (ht' : f t ∈ ({f x,f y} : Finset _)) :=
    (he n).trace μ K hK dg (P) hm hp hj z _
      (section_compression dg R hn hc z W hw _ hu hs B hb) hu hs htr ha hi hsep
      (Corner.toBiInvariant μ K hK |>.symm <| ⟨f t,hf _ ht'⟩) _
      (section_compression dg R hn hc z W hw _ (ho n (f t)).1 (ho n (f t)).2.1 _ (ht t n))
  exact ⟨_,h x (by simp),h y (by simp)⟩

include hn hc hj he ho hi hsep ht in
/-- A single local character works for all the powers, with one scalar per power. -/
theorem section_trace : ∃ C : ℕ → ℂ, ∀ x n,
    operatorTrace (summandCompression W (T x n)) = Character.distribution μ π ha (f x) * C n := by
  classical
  have hp := pair_trace μ dg R hn hc z k W hw hj he ho ha hi hsep f T ht
  by_cases hy : ∃ y, Character.distribution μ π ha (f y) ≠ 0
  · obtain ⟨y,hy⟩ := hy
    refine ⟨fun n => operatorTrace (summandCompression W (T y n)) / Character.distribution μ π ha (f y),
      fun x n => ?_⟩
    obtain ⟨d,hx,hd⟩ := hp x y n
    dsimp only
    rw [hx,hd,mul_div_cancel_left₀ _ hy]
  · refine ⟨0,fun x n => ?_⟩
    obtain ⟨d,hx,_⟩ := hp x x n
    rw [hx,not_ne_iff.mp (fun h => hy ⟨x,h⟩),zero_mul,zero_mul]

include hn hc hj he ho ht in
theorem section_summand_traces {I : Type*} (U : I → Submodule ℂ H) [∀ i, CompleteSpace (U i)]
    (hU : ∀ i g, ∀ v ∈ U i, R g v ∈ U i)
    (hs : ∀ i, ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (ρ : Representation ℂ G M),
      IsAdmissible ρ ∧ ρ.IsIrreducible ∧ OccurrencesSeparate (restrictAction R (U i) (hU i)) j ρ) :
    ∃ L : I → X → ℂ, (∀ i, IsSectionCharacter μ f (L i)) ∧ ∀ i, ∃ C : ℕ → ℂ, ∀ x n,
      operatorTrace (summandCompression (U i) (T x n)) = L i x * C n := by
  have hex (i : I) : ∃ l : X → ℂ, IsSectionCharacter μ f l ∧ ∃ C : ℕ → ℂ, ∀ x n,
      operatorTrace (summandCompression (U i) (T x n)) = l x * C n := by
    obtain ⟨M,hM,hM',ρ,hρ,hi',hsep'⟩ := hs i
    refine ⟨fun x => Character.distribution μ ρ hρ (f x),
      ⟨M,hM,hM',ρ,hρ,hi',1,fun _ => (one_mul _).symm⟩,?_⟩
    exact section_trace μ dg R hn hc z k (U i) (hU i) hj he ho hρ hi' hsep' f T ht
  choose L hL hC using hex
  exact ⟨L,hL,hC⟩

end Langlands.KazhdanPatterson.KPArchRadial
