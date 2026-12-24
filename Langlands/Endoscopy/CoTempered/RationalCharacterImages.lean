import Langlands.Endoscopy.CoTempered.RationalAssignedImages

/-! # Removing a common character from a full comparison -/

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
    (χ : G →* ℂˣ) (hχ : H ≤ χ.ker) {ho : IsOpen (χ.ker : Set G)}
    (J : E.FullComparison C t A (SmoothRep.twist χ ho X))

include J hχ in
private theorem twisted_finite : (SmoothRep.restrictSubgroup H X).HasFiniteLength := by
  have eq : (twist χ X.representation).comp H.subtype = X.representation.comp H.subtype := by
    apply MonoidHom.ext
    intro k
    apply LinearMap.ext
    intro x
    change (χ k.val : ℂ) • X.representation k.val x = X.representation k.val x
    have he : χ k.val = 1 := hχ k.property
    rw [he, Units.val_one, one_smul]
  let e : SmoothRep.restrictSubgroup H (SmoothRep.twist χ ho X) ≅ SmoothRep.restrictSubgroup H X :=
    SmoothRep.mkIso (equivOfRepresentationEq eq)
  exact SmoothRep.hasFiniteLength_of_iso e J.operator.mem

/-- A comparison ending at the twist of the chosen target gives a comparison
on its untwisted operators, with the original linear map. -/
def untwisted : TerminalOperatorModel H.subtype (SmoothRep.finiteLengthProperty H)
    E.aubertAction.{u,v} (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)) χ
    X.representation A.representation where
  trivial k := hχ k.property
  smooth := (SmoothRep.restrictSubgroup H X).isSmooth
  mem := J.twisted_finite χ hχ
  source := J.operator.source
  belongs := J.operator.belongs
  full := A.isSmooth
  ident := J.operator.ident
  total := SmoothRep.equivOfIso J.iso

theorem untwisted_natural (J' : E.FullComparison C t A' (SmoothRep.twist χ ho X'))
    (f : A.representation.IntertwiningMap A'.representation) :
    (J.untwisted χ hχ).Natural (J'.untwisted χ hχ) f := J.natural J' f


variable [E.aubertAction.{u,v}.Faithful]
    {Z : Type u} [Group Z] [TopologicalSpace Z]
    {Q : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ Z)}
    (I : Q.FullSubcategory ⥤ (SmoothRep.finiteLengthProperty.{u,max (u+1) v} H).FullSubcategory)
    [I.Additive] [I.Linear ℂ]
    (B : X.representation.IntertwiningMap X.representation)
    (R : A.representation.IntertwiningMap A.representation) (hR : Function.Bijective R)

def untwistedModel : AubertModel.{u,max (u+1) v,u} X.representation B A.representation R :=
  (J.untwisted χ hχ).model I B R hR (J.untwisted_natural χ hχ J)

theorem untwistedModel_fullEndomorphisms : (J.untwistedModel χ hχ I B R hR).FullEndomorphisms :=
  (J.untwisted χ hχ).fullEndomorphisms I B R hR (J.untwisted_natural χ hχ J) inferInstance

def untwistedTerminal : (J.untwistedModel χ hχ I B R hR).TerminalComparison A.isSmooth
    (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)) :=
  (J.untwisted χ hχ).asTerminal I B R hR (J.untwisted_natural χ hχ J)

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
    (M : L.AubertModels.{u,max (u+1) v}) (a c : Y → L.Irr.{u,max (u+1) v})
    (src : ∀ i, Representation.Equiv ((τ i).comp b.toMonoidHom) (L.model (a i)).representation)
    (label : ∀ i, M.dual (a i) = c i)
    (χ : L.X →* ℂˣ) (hχ : L.identity.toSubgroup ≤ χ.ker)
    {ho : IsOpen (χ.ker : Set L.X)}
    (J : E.FullComparison C t (SmoothRep.pullback b (SmoothRep.of σ hs)) (SmoothRep.twist χ ho X))
    (parts : ∀ i, E.Assignment.{u,v} C t M (a i) χ)

/-- Use the character of the total comparison on the
actual ranges of the inclusions, with the specified labels. -/
def untwistedImages : DualImages S X.representation (fun i => (L.model (c i)).representation) :=
  DualImages.ofCommonCharacter S M b
    (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)) hs X.representation
    a c (fun i => L.model (a i)) src label χ (ComponentAssignment.open_kernel D χ hχ)
    (J.part S b hs M a src χ hχ parts)
    (J.untwisted χ hχ).total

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
theorem untwistedImages_total (x : (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj
    (SmoothRep.pullback b (SmoothRep.of σ hs))) :
    (J.untwistedImages S b hs M a c src label χ hχ parts).total x =
      (J.untwistedTerminal χ hχ I B R hR).comparison x :=
  ((J.untwisted χ hχ).asTerminal_apply I B R hR (J.untwisted_natural χ hχ J) x).symm

end
end Langlands.Endoscopy.CoTempered.RationalRealization.FullComparison
