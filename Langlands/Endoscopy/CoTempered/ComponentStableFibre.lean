import Langlands.Endoscopy.CoTempered.ComponentTransfer
import Langlands.Endoscopy.CoTempered.ComponentTerminalRetract
import Langlands.Endoscopy.CoTempered.ComponentSourceTrace

/-! # Full terminal comparison by the geometric lemma at a stable fibre -/

noncomputable section
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Aubert.Twisted Langlands.Endoscopy.Classification
open Langlands.Group.RelativeWeylIndexing Langlands.Aubert.General MeasureTheory
open Classical BaseChange
universe g r g' r' u w j h i' y

namespace ComponentEuler
variable {L : LocalGroup.{g}}
  [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
  {D : IndexTwo L.identity.toSubgroup}
  {ι : Type g} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  (Z : CenterRanks) (μ : Measure L.identity.toSubgroup) [μ.IsHaarMeasure]
variable {L' : LocalGroup.{g'}}
  [LocallyCompactSpace L'.identity.toSubgroup] [NonarchimedeanGroup L'.identity.toSubgroup]
  {D' : IndexTwo L'.identity.toSubgroup}
  {ι' : Type i'} [Fintype ι'] [LinearOrder ι'] (C' : IndexTwo.TerminalData D' ι')
  (M' : L'.AubertModels.{g',max g' r'}) (d : ℕ)
  (ν : Measure L'.identity.toSubgroup) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {B : Type u} [Fintype B] (e : B ≃ {i // i ≤ C.action.a i})
  (p : Finset ι) (e' : retained e p ≃ {i // i ≤ C'.action.a i})
  {W : Type w} [Group W] [Fintype W] {N : CoxeterMatrix B} (cs : CoxeterSystem N W)
  (hp : p.map C.action.a.toEmbedding = p)
  {Y : Type (max g r)} [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ L.X Y)
  (A : SmoothRep.{0,g,max g r} ℂ L.X) (π' : L'.Irr.{g',max g' r'})
  (E : ExactTerminal C A (p.card + d)) (E' : ExactTerminal C' (L'.model π') d)
  (rank' : M'.rank π' = d + (Z.levi C.action.a p).total)
  (compute' : M'.Computes π') (outer' : StableTerms C' M' π' d (Z.levi C.action.a p) ν E')
  (F : W → Finset B → Piece.{g,y} L.identity.toSubgroup) (I : InductionChart D D')
  (filtered : FilteredTerms C e p cs A F) (models : InducedModels C C' M' e p e' cs ρ π' F I)

include hp E rank' compute' outer' filtered models in
/-- The connected comparison supplies target admissibility. On the ambient
side the terminal model can be used directly in the folded Euler sum. -/
theorem trace_of_models
    (q : Representation.Equiv ((C.fullObj (p.card + d) A).representation.comp
      L.identity.toSubgroup.subtype) (ρ.comp L.identity.toSubgroup.subtype)) :
    ComponentFamily.TraceAgreement D μ (C.fullObj (p.card + d) A).representation ρ
      (Z.correction D D.ε : ℂ) := by
  let u := (SmoothRep.equivOfIso ((C.restriction.{g,g,r} (p.card + d)).app A)).symm
  have adm := isAdmissible_of_equiv (u.trans q) E.terminal
  have terms := geometricTerms_of_models C μ C' M' d ν e p e' cs ρ π' A E E' adm F I
    outer'.1 filtered models
  apply Z.normalize D C.action.a p C.square hp D'
  apply trace_of_expansion C A μ C' (L'.model π') d ν e p e' cs ρ hp E E'
    (Representation.Equiv.refl _) adm
  intro f
  obtain ⟨f', weight, hf', hg, hl, hρ⟩ := terms f
  refine ⟨outerRestriction C'.isOpen D' f', weight, hg, hl, ?_⟩
  rw [outside_assigned C' M' π' d (Z.levi C.action.a p) ν E' rank' outer' compute' f' hf', hρ]

end ComponentEuler

namespace DualImages
open ComponentEuler
variable {G : Type g} [Group G] [TopologicalSpace G]
  {V : Type (max g r)} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
  {J : Type j} [Fintype J] {U : J → Type (max g r)}
  [∀ b, AddCommGroup (U b)] [∀ b, Module ℂ (U b)]
  {τ : ∀ b, Representation ℂ G (U b)} (S : Summands σ τ)
  {L : LocalGroup.{g}}
  [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
  {D : IndexTwo L.identity.toSubgroup}
  {ι : Type g} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  (M : L.AubertModels.{g,max g r}) (Z : CenterRanks)
  (μ : Measure L.identity.toSubgroup) [μ.IsHaarMeasure]
  (p : Finset ι) (d : ℕ)
  (b : L.X ≃ₜ* G) (hs : IsSmooth σ)
  (a : J → L.Irr.{g,max g r})
  (src : ∀ j, Representation.Equiv ((τ j).comp b.toMonoidHom) (L.model (a j)).representation)
  (E : ExactTerminal C (SmoothRep.pullback b (SmoothRep.of σ hs)) (p.card + d))
  {L' : LocalGroup.{g'}} (M' : L'.AubertModels.{g',max g' r'}) (π' : L'.Irr.{g',max g' r'})
  (rank' : M'.rank π' = d + (Z.levi C.action.a p).total)
  (rank : ∀ j, M.rank (a j) = M'.rank π') (compute : ∀ j, M.Computes (a j))
  (inner : ∀ j, InnerTerms C M (a j) (p.card + d) Z μ (E.summand S j _ (src j)))
  (outer : ∀ j, StableTerms C M (a j) (p.card + d) Z μ (E.summand S j _ (src j)))

/-- The Levi rank fixes the degree sign on every old constituent. The
Euler calculation for each one uses the retract of the ambient complex. -/
private def fibrePart (j : J) : (C.fullObj (p.card + d) (L.model (a j))).representation.Equiv
    (twist (Z.correction D) (M.sharp (a j)).representation) := by
  have hr : M.rank (a j) = p.card + d + Z.total := by
    rw [rank j, rank']
    change d + (Z.total + p.card) = _
    omega
  exact Classical.choice ((assigned_label.{g,r,g} C M (a j) (p.card + d) Z μ
    ⟨E.summand S j _ (src j), hr, inner j, outer j, compute j⟩).assigned (Z.trivial_on D))

end DualImages

namespace DualImages
open ComponentEuler
variable {G : Type g} [Group G] [TopologicalSpace G]
  {V : Type (max g r)} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
  {J : Type j} [Fintype J] {U : J → Type (max g r)}
  [∀ b, AddCommGroup (U b)] [∀ b, Module ℂ (U b)]
  {τ : ∀ b, Representation ℂ G (U b)} (S : Summands σ τ)
  {L : LocalGroup.{g}}
  [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
  {D : IndexTwo L.identity.toSubgroup}
  {ι : Type g} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  (M : L.AubertModels.{g,max g r}) (Z : CenterRanks)
  (μ : Measure L.identity.toSubgroup) [μ.IsHaarMeasure]
  {L' : LocalGroup.{g'}}
  [LocallyCompactSpace L'.identity.toSubgroup] [NonarchimedeanGroup L'.identity.toSubgroup]
  {D' : IndexTwo L'.identity.toSubgroup}
  {ι' : Type i'} [Fintype ι'] [LinearOrder ι'] (C' : IndexTwo.TerminalData D' ι')
  (M' : L'.AubertModels.{g',max g' r'}) (d : ℕ)
  (ν : Measure L'.identity.toSubgroup) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {B : Type u} [Fintype B] (e : B ≃ {i // i ≤ C.action.a i})
  (p : Finset ι) (e' : retained e p ≃ {i // i ≤ C'.action.a i})
  {W : Type w} [Group W] [Fintype W] {N : CoxeterMatrix B} (cs : CoxeterSystem N W)
  (hp : p.map C.action.a.toEmbedding = p)
  (b : L.X ≃ₜ* G) (hs : IsSmooth σ)
  {Y : Type (max g r)} [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ L.X Y)
  (a c : J → L.Irr.{g,max g r})
  (src : ∀ i, Representation.Equiv ((τ i).comp b.toMonoidHom) (L.model (a i)).representation)
  (label : ∀ i, M.dual (a i) = c i)
  [SigmaCompactSpace L.identity.toSubgroup]
  (π' : L'.Irr.{g',max g' r'})
  (E : ExactTerminal C (SmoothRep.pullback b (SmoothRep.of σ hs)) (p.card + d))
  (E' : ExactTerminal C' (L'.model π') d)
  (rank' : M'.rank π' = d + (Z.levi C.action.a p).total)
  (compute' : M'.Computes π') (outer' : StableTerms C' M' π' d (Z.levi C.action.a p) ν E')
  (F : W → Finset B → Piece.{g,y} L.identity.toSubgroup) (I : InductionChart D D')
  (filtered : FilteredTerms C e p cs (SmoothRep.pullback b (SmoothRep.of σ hs)) F)
  (models : InducedModels C C' M' e p e' cs ρ π' F I)
  (rank : ∀ j, M.rank (a j) = M'.rank π') (compute : ∀ j, M.Computes (a j))
  (inner : ∀ j, InnerTerms C M (a j) (p.card + d) Z μ (E.summand S j _ (src j)))
  (outer : ∀ j, StableTerms C M (a j) (p.card + d) Z μ (E.summand S j _ (src j)))
  (irr : ∀ j, (SmoothRep.restrictSubgroup L.identity.toSubgroup (M.sharp (a j))).IsIrreducible)
  (sep : ∀ j k, Nonempty (Representation.Equiv
    ((M.sharp (a j)).representation.comp L.identity.toSubgroup.subtype)
    ((M.sharp (a k)).representation.comp L.identity.toSubgroup.subtype)) → j = k)
  {A : ρ.IntertwiningMap ρ}
  {R : Representation.IntertwiningMap (σ.comp b.toMonoidHom) (σ.comp b.toMonoidHom)}
  {O : AubertModel.{g,max g r,h} ρ A (σ.comp b.toMonoidHom) R}
  (P : O.TerminalComparison (isSmooth_comp b.toMonoidHom b.continuous hs)
    (C.fullFunctor.{g,g,r} (p.card + d)))
  (range : L.identity.toSubgroup ≤ O.restrict.range)

/-- On this fibre, the folded filtrations and the character formulas
identify the total map and the full assigned images. -/
def ofStableFibre : DualImages S ρ (fun j => (L.model (c j)).representation) :=
  ofSourceTrace S b (C.fullFunctor.{g,g,r} (p.card + d)) hs (fun j => L.model (a j)) src D M ρ a c label
    (Z.correction D) (Z.trivial_on D)
    (fibrePart S C M Z μ p d b hs a src E M' π' rank' rank compute inner outer) irr sep P range μ
    (trace_of_models C Z μ C' M' d ν e p e' cs hp ρ _ π' E E' rank' compute' outer' F I
      filtered models (P.onComponent range))

theorem ofStableFibre_total (x) :
    (ofStableFibre S C M Z μ C' M' d ν e p e' cs hp b hs ρ a c src label π' E E' rank' compute' outer'
      F I filtered models rank compute inner outer irr sep P range).total x = P.comparison x := rfl

include hp rank' compute' outer' filtered models rank compute inner outer irr sep P range in
theorem fullEndomorphisms_of_stable_fibre (stable : O.Q.IsStableUnderRetracts) :
    O.FullEndomorphisms :=
  fullEndomorphisms_of_source_trace S b (C.fullFunctor.{g,g,r} (p.card + d)) hs (fun j => L.model (a j)) src D M ρ a
    (Z.correction D) (Z.trivial_on D)
    (fibrePart S C M Z μ p d b hs a src E M' π' rank' rank compute inner outer) irr sep P range μ
    (trace_of_models C Z μ C' M' d ν e p e' cs hp ρ _ π' E E' rank' compute' outer' F I
      filtered models (P.onComponent range)) stable

end DualImages
end Langlands.Endoscopy.CoTempered
