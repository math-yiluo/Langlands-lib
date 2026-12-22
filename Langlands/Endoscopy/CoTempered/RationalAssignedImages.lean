import Langlands.Endoscopy.CoTempered.RationalSummandAssignment

/-! # A common comparison for full endomorphisms and assigned summand images -/

noncomputable section
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v j

namespace Langlands.Endoscopy.CoTempered.RationalRealization.FullComparison
open Langlands.Endoscopy.Classification Aubert.Twisted

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

section
variable {G : Type u} [Group G] [TopologicalSpace G]
    {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {D : IndexTwo H} {E : RationalRealization F H} {C : D.TerminalData E.chart.Roots}
    {t : ℕ} {A X A' X' : SmoothRep.{0,u,max (u+1) v} ℂ G}
    (J : E.FullComparison C t A X)

/-- Present the comparison in other models for the old and new inductions. -/
def changeModels (a : A' ≅ A) (x : X ≅ X') : E.FullComparison.{u,v} C t A' X' where
  matchesFamily := J.matchesFamily
  rank := by
    let e := (SmoothRep.restrictSubgroupFunctor H).mapIso a
    exact ⟨SmoothRep.hasFiniteLength_of_iso e.symm J.rank.1,
      rank_of_injection J.rank.2 (SmoothRep.equivOfIso e).toIntertwiningMap
        (SmoothRep.equivOfIso e).injective⟩
  iso := (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).mapIso a ≪≫ J.iso ≪≫ x

variable (χ : G →* ℂˣ) (hχ : H ≤ χ.ker) (p : X.representation.Equiv (twist χ X.representation))

/-- A self-twist of the total target absorbs the same correction as the
one used for the irreducible images. -/
def corrected : TerminalOperatorModel H.subtype (SmoothRep.finiteLengthProperty H)
    E.aubertAction.{u,v} (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)) χ
    X.representation A.representation where
  trivial k := hχ k.property
  smooth := J.operator.smooth
  mem := J.operator.mem
  source := J.operator.source
  belongs := J.operator.belongs
  full := A.isSmooth
  ident := J.operator.ident
  total := (SmoothRep.equivOfIso J.iso).trans p

theorem corrected_natural (J' : E.FullComparison C t A' X')
    (p' : X'.representation.Equiv (twist χ X'.representation))
    (f : A.representation.IntertwiningMap A'.representation) :
    (J.corrected χ hχ p).Natural (J'.corrected χ hχ p') f :=
  J.natural J' f

variable [E.aubertAction.{u,v}.Faithful]
    {Z : Type u} [Group Z] [TopologicalSpace Z]
    {Q : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ Z)}
    (I : Q.FullSubcategory ⥤ (SmoothRep.finiteLengthProperty.{u,max (u+1) v} H).FullSubcategory)
    [I.Additive] [I.Linear ℂ]
    (B : X.representation.IntertwiningMap X.representation)
    (R : A.representation.IntertwiningMap A.representation) (hR : Function.Bijective R)

def correctedModel : AubertModel.{u,max (u+1) v,u} X.representation B A.representation R :=
  (J.corrected χ hχ p).model I B R hR (J.corrected_natural χ hχ p J p)

theorem correctedModel_fullEndomorphisms : (J.correctedModel χ hχ p I B R hR).FullEndomorphisms :=
  (J.corrected χ hχ p).fullEndomorphisms I B R hR (J.corrected_natural χ hχ p J p) inferInstance

def correctedTerminal : (J.correctedModel χ hχ p I B R hR).TerminalComparison A.isSmooth
    (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)) :=
  (J.corrected χ hχ p).asTerminal I B R hR (J.corrected_natural χ hχ p J p)

end

section
variable {L : LocalGroup.{u}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} {C : D.TerminalData E.chart.Roots} {t : ℕ}
    {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type (max (u+1) v)} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
    {Y : Type j} [Fintype Y] {U : Y → Type (max (u+1) v)} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] {τ : ∀ i, Representation ℂ G (U i)} (S : Summands σ τ)
    (b : L.X ≃ₜ* G) (hs : IsSmooth σ) {X : SmoothRep.{0,u,max (u+1) v} ℂ L.X}
    (J : E.FullComparison C t (SmoothRep.pullback b (SmoothRep.of σ hs)) X)
    (M : L.AubertModels.{u,max (u+1) v}) (a c : Y → L.Irr.{u,max (u+1) v})
    (src : ∀ i, Representation.Equiv ((τ i).comp b.toMonoidHom) (L.model (a i)).representation)
    (label : ∀ i, M.dual (a i) = c i)
    (χ : L.X →* ℂˣ) (hχ : L.identity.toSubgroup ≤ χ.ker)
    (p : X.representation.Equiv (twist χ X.representation))
    (parts : ∀ i, E.Assignment.{u,v} C t M (a i) χ)

include J S src in
theorem summand_rank (i : Y) :
    E.rankProperty.{u,v} t (SmoothRep.restrictSubgroup L.identity.toSubgroup (L.model (a i))) := by
  let f : Representation.IntertwiningMap ((τ i).comp b.toMonoidHom) (σ.comp b.toMonoidHom) :=
    ⟨(S.inc i).toLinearMap, fun x => (S.inc i).isIntertwining' (b x)⟩
  let g := f.comp (src i).symm.toIntertwiningMap
  refine rank_of_injection J.rank.2 ⟨g.toLinearMap, fun k => g.isIntertwining' k.val⟩ ?_
  intro x y e
  change S.inc i ((src i).symm x) = S.inc i ((src i).symm y) at e
  apply (src i).symm.injective
  have h := congrArg (S.proj i) e
  rw [S.retract, S.retract] at h
  exact h

def part (i : Y) :=
  Classical.choice (Matches.assignment.{u,v} (F := F) (L := L) (C := C) (D := D)
    (E := E) (t := t) (m := J.matchesFamily) (M := M) (π := a i) (χ := χ) (hχ := hχ)
    (rπ := summand_rank.{u,v,j} (S := S) (b := b) (hs := hs) (J := J) (a := a) (src := src) i)
    (d := parts i))

/-- Apply a single corrected functor to the total object and to the
actual ranges of the inclusions, with the specified labels. -/
def images : DualImages S X.representation (fun i => (L.model (c i)).representation) :=
  DualImages.ofCommonCharacter S M b
    (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)) hs X.representation
    a c (fun i => L.model (a i)) src label χ (ComponentAssignment.open_kernel D χ hχ)
    (J.part S b hs M a src χ hχ parts)
    (J.corrected χ hχ p).total

variable [E.aubertAction.{u,v}.Faithful]
    {Z : Type u} [Group Z] [TopologicalSpace Z]
    {Q : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ Z)}
    (I : Q.FullSubcategory ⥤
      (SmoothRep.finiteLengthProperty.{u,max (u+1) v} L.identity.toSubgroup).FullSubcategory)
    [I.Additive] [I.Linear ℂ]
    (B : X.representation.IntertwiningMap X.representation)
    (R : Representation.IntertwiningMap (σ.comp b.toMonoidHom) (σ.comp b.toMonoidHom))
    (hR : Function.Bijective R)

/-- The operator and the summand maps use the very same connected comparison. -/
theorem images_total (x : (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj
    (SmoothRep.pullback b (SmoothRep.of σ hs))) :
    (J.images S b hs M a c src label χ hχ p parts).total x =
      (J.correctedTerminal χ hχ p I B R hR).comparison x :=
  ((J.corrected χ hχ p).asTerminal_apply I B R hR (J.corrected_natural χ hχ p J p) x).symm

end
end Langlands.Endoscopy.CoTempered.RationalRealization.FullComparison
