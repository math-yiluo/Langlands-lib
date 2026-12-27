import Langlands.Endoscopy.CoTempered.ComponentFixedFaces
import Langlands.Endoscopy.CoTempered.ComponentTransfer

/-! # Component trace comparison on ordinary fixed Weyl cells -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl
open Langlands.Aubert.Twisted Langlands.Endoscopy.Classification
open Langlands.Group.RelativeWeylIndexing Langlands.Aubert.General
open BaseChange MeasureTheory HarmonicAnalysis Classical
universe g r v g' r' u w j h i i'

variable {L : LocalGroup.{g}}
  [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
  {D : IndexTwo L.identity.toSubgroup}
  {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  (Z : CenterRanks) (μ : Measure L.identity.toSubgroup) [μ.IsHaarMeasure]
  {L' : LocalGroup.{g'}}
  [LocallyCompactSpace L'.identity.toSubgroup] [NonarchimedeanGroup L'.identity.toSubgroup]
  {D' : IndexTwo L'.identity.toSubgroup}
  {ι' : Type i'} [Fintype ι'] [LinearOrder ι'] (C' : IndexTwo.TerminalData D' ι')
  (M' : L'.AubertModels.{g',max g' r'}) (d : ℕ)
  (ν : Measure L'.identity.toSubgroup) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {W : Type w} [Group W] [Fintype W] {N : CoxeterMatrix ι} (cs : CoxeterSystem N W)
  (J : Finset ι) (θ : MulAut W) (e : ι' ≃ ↥(associatedSubset cs J))
  {U : Type r} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ L.X U)
  (A : SmoothRep.{0,g,max g v} ℂ L.X) (π' : L'.Irr.{g',max g' r'})
  (F : W → Finset ι → Piece.{g,h} L.identity.toSubgroup) (I : InductionChart D D')

local notation "K" => L.identity.toSubgroup
local notation "R" => SmoothRep.restrictSubgroup (K) A
local notation "p" => cut cs J
local notation "Z'" => Z.levi C.action.a (p)

/-- Fixed grades of a filtration at a stable face, using the ordinary
Coxeter system. The same model is used whenever both indices agree. -/
def Filtered : Prop :=
  ∀ (s : Finset ι) (hs : s.map C.action.a.toEmbedding = s),
    OrbitFiltration (Rep.of (Complex.termRepresentation C.P C.M C.U C.dec C.closed R s))
      (termTransport C.dec C.closed C.action R R (A.representation D.ε) (C.component A) hs)
      (fun w : ↥(representatives cs J θ s) => F w.val (simpleImage cs w.val sᶜ ∩ J))

/-- On the longest cell the component operators are those induced from
the natural transports on the stable Levi terms. -/
def LongestModels : Prop :=
  ∀ (t : Finset ι') (ht : t.map C'.action.a.toEmbedding = t),
    let Y := F (longestRep cs J) (label cs J e t)
    I.Matches (termExtension C' (L'.model π') ht) Y.obj.ρ Y.op

variable (diag : Diagram cs J C.action.a θ)
  (he : ∀ k, inclusion cs J e (C'.action.a k) = C.action.a (inclusion cs J e k))
  (E : ExactTerminal C A ((cut cs J).card + d)) (E' : ExactTerminal C' (L'.model π') d)
  (rank' : M'.rank π' = d + (Z.levi C.action.a (cut cs J)).total)
  (compute' : M'.Computes π')
  (outer' : StableTerms C' M' π' d (Z.levi C.action.a (cut cs J)) ν E')
  (filtered : Filtered C cs J θ A F) (models : LongestModels C' cs J e π' F I)
  (target : I.Matches (ComponentFamily.extension D' (M'.sharp π').representation)
    (ρ.comp L.identity.toSubgroup.subtype) (ρ D.ε))

omit [ν.IsMulRightInvariant] in
include diag he filtered models in
/-- Sum the fixed grades and transfer only the surviving terms. -/
theorem sum_transfer (E : ExactTerminal C A ((p).card + d))
    (E' : ExactTerminal C' (L'.model π') d) (f : SchwartzBruhat (K))
    (φ : SchwartzBruhat L'.identity.toSubgroup)
    (tr : I.Transfers.{_,_,max g' r'} μ ν f φ) :
    (∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.map C.action.a.toEmbedding = s),
      (-1 : ℂ) ^ orbitCount C.action.a s * term C A ((p).card + d) μ E s f) =
    ((-1 : ℂ) ^ (p).card * orientationSign C.action.a (p)) *
    ∑ t ∈ Finset.univ.filter (fun t : Finset ι' => t.map C'.action.a.toEmbedding = t),
      (-1 : ℂ) ^ orbitCount C'.action.a t * term C' (L'.model π') d ν E' t φ := by
  refine Eq.trans ?_ (Eq.trans (levi_sum e diag C'.square he (fun w l => (F w l).trace μ f)) ?_)
  · refine Finset.sum_congr rfl fun s hs => congrArg _ ?_
    have h := (Finset.mem_filter.mp hs).2
    unfold term naturalTrace
    rw [dite_eq_left h, (filtered s h).trace μ (termAdmissible E.degrees s), LinearMap.sum_apply]
    exact (Finset.sum_subtype (representatives cs J θ s) (fun _ => Iff.rfl)
      (fun w => (F w (simpleImage cs w sᶜ ∩ J)).trace μ f)).symm
  · refine congrArg _ (Finset.sum_congr rfl fun t ht => congrArg _ ?_)
    have h := (Finset.mem_filter.mp ht).2
    unfold term naturalTrace
    rw [dite_eq_left h]
    exact (models t h).trace μ ν tr (termAdmissible E'.degrees t) _

variable {V : Type u} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ L.X V}

include diag he E rank' compute' outer' filtered models target in
/-- The trace comparison with the assigned inducing coefficient. The
connected equivalence supplies admissibility of the target. -/
theorem trace_of_models (q : σ.Equiv (C.fullObj ((p).card + d) A).representation)
    (qc : Representation.Equiv (σ.comp (K).subtype) (ρ.comp (K).subtype)) :
    ComponentFamily.TraceAgreement D μ σ ρ (Z.correction D D.ε : ℂ) := by
  obtain ⟨a, ht⟩ := terminal_trace C A ((p).card + d) μ E q
  have b := isAdmissible_of_equiv qc a
  refine ⟨a, b, ?_⟩
  ext f
  obtain ⟨φ, tr⟩ := InductionChart.exists_transfer.{g,g',max g' r'} I μ ν f
  obtain ⟨f', hf', eq⟩ := exists_outer_lift D' C'.isOpen φ
  have a' := Tempered.ResidualSplitting.isAdmissible_comp_subtype_of_isOpen
    L'.identity.toSubgroup C'.isOpen (M'.admissible π')
  have htr : twistedDistribution μ (ρ.comp (K).subtype) b (ρ D.ε) f =
      twistedDistribution ν ((M'.sharp π').representation.comp L'.identity.toSubgroup.subtype)
        a' ((M'.sharp π').representation D'.ε) φ := target.trace μ ν tr a' b
  have hl := (compute' f').2 hf'
  rw [outer'.2 f' hf', rank', (Z').degree D' d,
    character_of_vanish_on C'.isOpen L'.haar ν outer'.1 D' _ (M'.admissible π') a' f' hf',
    eq, ← htr] at hl
  have hl' : (∑ t ∈ Finset.univ.filter (fun t : Finset ι' => t.map C'.action.a.toEmbedding = t),
        (-1 : ℂ) ^ orbitCount C'.action.a t * term C' (L'.model π') d ν E' t φ) =
      ((Z').correction D' D'.ε : ℂ) * (-1 : ℂ) ^ d *
        twistedDistribution μ (ρ.comp (K).subtype) b (ρ D.ε) f := by
    apply mul_left_cancel₀ (pow_ne_zero (Z').fixed (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
    refine Eq.trans ?_ (hl.trans (by ring))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [pow_add, mul_assoc]
  change twistedDistribution μ (σ.comp (K).subtype) a (σ D.ε) f =
    (Z.correction D D.ε : ℂ) * twistedDistribution μ (ρ.comp (K).subtype) b (ρ D.ε) f
  apply mul_left_cancel₀ (pow_ne_zero ((p).card + d) (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
  rw [← ht, sum_transfer C μ C' d ν cs J θ e A π' F I diag he filtered models E E' f φ tr,
    hl', ← Z.transfer D C.action.a (p) C.square diag.cut_stable D', pow_add]
  ring

end Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl
