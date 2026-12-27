import Langlands.Endoscopy.CoTempered.RationalAssembledImages

/-! # Matching the assembled terminal comparison to character labels -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
universe u v j

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open Langlands.Endoscopy.Classification Aubert.General.RationalPointFamily Aubert.Twisted ComponentEuler

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LocalGroup.{u}}
    [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
    {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} {C : D.TerminalData E.chart.Roots}
    (Z : CenterRanks) (M : L.AubertModels.{u,max (u+1) v})
    (ν : Measure L.identity.toSubgroup) [ν.IsHaarMeasure]
    (m : E.Matches C.family) (π : L.Irr.{u,max (u+1) v})

/-- Degree of the terminal quotient used on this particular label. -/
def Matches.labelDegree : ℕ := Fintype.card E.chart.Roots -
  (m.irreducibleRank.{u,v} (A := L.model π) π.val.exists_eq.choose_spec.choose).val

/-- The rank of each irreducible label supplies the exactness and vanishing
in its own terminal degree. -/
theorem Matches.labelExact : ExactTerminal.{u,max (u+1) v,u} C (L.model π) (m.labelDegree.{u,v} π) :=
  m.exactTerminal_of_rank (m.irreducibleRank.{u,v} (A := L.model π) π.val.exists_eq.choose_spec.choose).property

/-- Use the inner and outer character terms in the degree of the given label
to identify its assembled dual, including the extension across the component. -/
def Matches.assembledLabel
    (h : LabelTerms.{u,max (u+1) v,u} C M π (m.labelDegree.{u,v} π) Z ν) :
    (m.assembled.{u,v}.obj (L.model π)).representation.Equiv
      (twist (Z.correction D) (M.sharp π).representation) := by
  let r := m.irreducibleRank.{u,v} (A := L.model π) π.val.exists_eq.choose_spec.choose
  have ht : r.val ≤ Fintype.card E.chart.Roots := by
    by_contra! h
    have hs : Subsingleton (L.model π) :=
      rationalAubertRank_zero_of_lt.{u,v} E.chart.reductive E.chart.i E.chart.ν E.chart.maximal
        E.chart.generic r.val (E.rep (SmoothRep.restrictSubgroup L.identity.toSubgroup (L.model π)))
        r.property.2 (by rw [Nat.card_eq_fintype_card]; exact h)
    have hi : (L.model π).representation.IsIrreducible := π.val.exists_eq.choose_spec.choose
    have := (Representation.irreducible_iff_isSimpleModule_asModule (L.model π).representation).mp hi
    exact (not_nontrivial_iff_subsingleton.mpr hs)
      (IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X) (L.model π).representation.asModule)
  let i : E.RankIndex := ⟨r.val, Nat.lt_succ_of_le ht⟩
  exact (SmoothRep.equivOfIso (m.assembledIso i (A := L.model π) r.property.2)).trans
    (Classical.choice ((assigned_label.{u,max (u+1) v,u} C M π (m.labelDegree.{u,v} π) Z ν h).assigned
      (Z.trivial_on D)))

namespace AssembledComparison
variable {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type (max (u+1) v)} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
    {Y : Type j} [Fintype Y] {U : Y → Type (max (u+1) v)} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] {τ : ∀ i, Representation ℂ G (U i)} (S : Summands σ τ)
    (b : L.X ≃ₜ* G) (hs : IsSmooth σ) {X : SmoothRep.{0,u,max (u+1) v} ℂ L.X}
    (J : E.AssembledComparison C (Z.correction D) (SmoothRep.pullback b (SmoothRep.of σ hs)) X)
    (a c : Y → L.Irr.{u,max (u+1) v})
    (src : ∀ i, Representation.Equiv ((τ i).comp b.toMonoidHom) (L.model (a i)).representation)
    (label : ∀ i, M.dual (a i) = c i)
    (parts : ∀ i, LabelTerms.{u,max (u+1) v,u} C M (a i) (J.matchesFamily.labelDegree.{u,v} (a i)) Z ν)

/-- The same center correction works across all ranks in the splitting. -/
def centerImages : DualImages S X.representation (fun i => (L.model (c i)).representation) :=
  DualImages.ofCommonCharacter S M b J.matchesFamily.assembled.{u,v} hs X.representation
    a c (fun i => L.model (a i)) src label (Z.correction D) J.openKernel
    (fun i => J.matchesFamily.assembledLabel Z M ν (a i) (parts i)) J.operator.total

theorem centerImages_mapTotal (f : σ.IntertwiningMap σ) :
    (J.centerImages Z M ν S b hs a c src label parts).mapTotal f = J.operator.transport J.operator
      ⟨f.toLinearMap, fun x => f.isIntertwining' (b x)⟩ := by
  ext x
  rfl

variable {T : Type u} [Group T] [TopologicalSpace T]
    {Q : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ T)}
    (I : Q.FullSubcategory ⥤
      (SmoothRep.finiteLengthProperty.{u,max (u+1) v} L.identity.toSubgroup).FullSubcategory)
    [I.Additive] [I.Linear ℂ]
    (B : X.representation.IntertwiningMap X.representation)
    (R : Representation.IntertwiningMap (σ.comp b.toMonoidHom) (σ.comp b.toMonoidHom))
    (hR : Function.Bijective R)

theorem centerImages_total (x : J.matchesFamily.assembled.{u,v}.obj (SmoothRep.pullback b (SmoothRep.of σ hs))) :
    (J.centerImages Z M ν S b hs a c src label parts).total x = (J.terminal I B R hR).comparison x :=
  (J.operator.asTerminal_apply I B R hR (J.natural J) x).symm

end AssembledComparison
end Langlands.Endoscopy.CoTempered.RationalRealization
