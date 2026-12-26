import Langlands.Endoscopy.CoTempered.RationalAssembledIso
import Langlands.Endoscopy.CoTempered.RationalCenterImages

/-! # Full maps and assigned images for assembled terminal duality -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v j

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open Langlands.Endoscopy.Classification Aubert.General.RationalPointFamily Aubert.Twisted

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

section
variable {G : Type u} [Group G] [TopologicalSpace G]
    {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H] {D : IndexTwo H}

/-- A choice of full comparison allowing a common quotient character on the target. -/
structure AssembledComparison (E : RationalRealization F H) (C : D.TerminalData E.chart.Roots)
    (χ : G →* ℂˣ) (A X : SmoothRep.{0,u,max (u+1) v} ℂ G) where
  matchesFamily : E.Matches C.family
  source : (SmoothRep.restrictSubgroup H A).HasFiniteLength
  trivial : H ≤ χ.ker
  openKernel : IsOpen (χ.ker : Set G)
  iso : matchesFamily.assembled.{u,v}.obj A ≅ SmoothRep.twist χ openKernel X

namespace AssembledComparison
variable {E : RationalRealization F H} {C : D.TerminalData E.chart.Roots} {χ : G →* ℂˣ}
    {A X A' X' : SmoothRep.{0,u,max (u+1) v} ℂ G}
    (J : E.AssembledComparison C χ A X) (J' : E.AssembledComparison C χ A' X')

/-- Move both ends to concrete models while preserving the quotient character. -/
def changeModels (a : A' ≅ A) (x : X ≅ X') : E.AssembledComparison C χ A' X' where
  matchesFamily := J.matchesFamily
  source := SmoothRep.hasFiniteLength_of_iso ((SmoothRep.restrictSubgroupFunctor H).mapIso a.symm) J.source
  trivial := J.trivial
  openKernel := J.openKernel
  iso := J.matchesFamily.assembled.{u,v}.mapIso a ≪≫ J.iso ≪≫
    (SmoothRep.twistFunctor χ J.openKernel).mapIso x

include J in
theorem target_finite : (SmoothRep.restrictSubgroup H X).HasFiniteLength := by
  have eq : (twist χ X.representation).comp H.subtype = X.representation.comp H.subtype := by
    apply MonoidHom.ext
    intro k
    apply LinearMap.ext
    intro x
    change (χ k.val : ℂ) • X.representation k.val x = X.representation k.val x
    have he : χ k.val = 1 := J.trivial k.property
    rw [he, Units.val_one, one_smul]
  let e : SmoothRep.restrictSubgroup H (SmoothRep.twist χ J.openKernel X) ≅
      SmoothRep.restrictSubgroup H X := SmoothRep.mkIso (equivOfRepresentationEq eq)
  exact SmoothRep.hasFiniteLength_of_iso
    ((J.matchesFamily.assembledRestriction.{u,v}.app A).symm ≪≫
      (SmoothRep.restrictSubgroupFunctor H).mapIso J.iso ≪≫ e)
    (E.aubertFunctor_preservesFiniteLength.{u,v} _ J.source)

/-- Connected comparison and full map to the specified twist. -/
def operator : TerminalOperatorModel H.subtype (SmoothRep.finiteLengthProperty H)
    E.aubertAction.{u,v} J.matchesFamily.assembled.{u,v} χ X.representation A.representation where
  trivial k := J.trivial k.property
  smooth := (SmoothRep.restrictSubgroup H X).isSmooth
  mem := J.target_finite
  source := (SmoothRep.restrictSubgroup H A).isSmooth
  belongs := J.source
  full := A.isSmooth
  ident := SmoothRep.equivOfIso (J.matchesFamily.assembledRestriction.{u,v}.app A)
  total := SmoothRep.equivOfIso J.iso

theorem natural (f : A.representation.IntertwiningMap A'.representation) :
    J.operator.Natural J'.operator f := by
  intro x
  have h := J.matchesFamily.assembledRestriction.{u,v}.hom.naturality
    (SmoothRep.ofHom (A := A) (B := A') f)
  exact congrArg (fun g : SmoothRep.restrictSubgroup H (J.matchesFamily.assembled.{u,v}.obj A) ⟶
    E.aubertFunctor.{u,v}.obj (SmoothRep.restrictSubgroup H A') => SmoothRep.hom g x) h

/-- The comparison on connected maps lifts every full intertwiner, including
maps between induced objects that do not come from coefficient maps. -/
theorem restrict_transport (f : A.representation.IntertwiningMap A'.representation) :
    dualMap E.aubertAction J.operator.comparison J'.operator.comparison
        (restrictHom (SmoothRep.finiteLengthProperty H) H.subtype
          J.operator.source J.operator.belongs J'.operator.source J'.operator.belongs f) =
      restrictHom (SmoothRep.finiteLengthProperty H) H.subtype
        J.operator.smooth J.operator.mem J'.operator.smooth J'.operator.mem
        (J.operator.transport J'.operator f) :=
  J.operator.restrict_transport J'.operator f (J.natural J' f)

variable {Z : Type u} [Group Z] [TopologicalSpace Z]
    {Q : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ Z)}
    (I : Q.FullSubcategory ⥤ (SmoothRep.finiteLengthProperty.{u,max (u+1) v} H).FullSubcategory)
    [I.Additive] [I.Linear ℂ]
    (B : X.representation.IntertwiningMap X.representation)
    (R : A.representation.IntertwiningMap A.representation) (hR : Function.Bijective R)

def model : AubertModel.{u,max (u+1) v,u} X.representation B A.representation R :=
  J.operator.model I B R hR (J.natural J)

theorem fullEndomorphisms : (J.model I B R hR).FullEndomorphisms :=
  J.operator.fullEndomorphisms I B R hR (J.natural J) inferInstance

def terminal : (J.model I B R hR).TerminalComparison A.isSmooth J.matchesFamily.assembled.{u,v} :=
  J.operator.asTerminal I B R hR (J.natural J)

end AssembledComparison
end

variable {L : LocalGroup.{u}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} {C : D.TerminalData E.chart.Roots}
    (m : E.Matches C.family) (M : L.AubertModels.{u,max (u+1) v})
    (π : L.Irr.{u,max (u+1) v}) {χ : L.X →* ℂˣ}

/-- The label may have a different terminal degree from other labels of the same sum. -/
def Matches.assembledAssignment (χ : L.X →* ℂˣ) : Prop :=
  E.Assignment.{u,v} C (m.irreducibleRank.{u,v} (A := L.model π) π.val.exists_eq.choose_spec.choose).val M π χ

def Matches.assembledPart (hχ : L.identity.toSubgroup ≤ χ.ker)
    (d : m.assembledAssignment.{u,v} M π χ) :
    (m.assembled.{u,v}.obj (L.model π)).representation.Equiv (twist χ (M.sharp π).representation) := by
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
    (Classical.choice (m.assignment.{u,v} M π χ hχ r.property.2 d))

namespace AssembledComparison
variable {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type (max (u+1) v)} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
    {Y : Type j} [Fintype Y] {U : Y → Type (max (u+1) v)} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] {τ : ∀ i, Representation ℂ G (U i)} (S : Summands σ τ)
    (b : L.X ≃ₜ* G) (hs : IsSmooth σ) {X : SmoothRep.{0,u,max (u+1) v} ℂ L.X}
    (J : E.AssembledComparison C χ (SmoothRep.pullback b (SmoothRep.of σ hs)) X)
    (a c : Y → L.Irr.{u,max (u+1) v})
    (src : ∀ i, Representation.Equiv ((τ i).comp b.toMonoidHom) (L.model (a i)).representation)
    (label : ∀ i, M.dual (a i) = c i)
    (parts : ∀ i, J.matchesFamily.assembledAssignment.{u,v} M (a i) χ)

/-- Transport the whole splitting, with the same quotient character at each rank. -/
def images : DualImages S X.representation (fun i => (L.model (c i)).representation) :=
  DualImages.ofCommonCharacter S M b J.matchesFamily.assembled.{u,v} hs X.representation
    a c (fun i => L.model (a i)) src label χ J.openKernel
    (fun i => J.matchesFamily.assembledPart M (a i) J.trivial (parts i)) J.operator.total

theorem images_mapTotal (f : σ.IntertwiningMap σ) :
    (J.images M S b hs a c src label parts).mapTotal f = J.operator.transport J.operator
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

theorem images_total (x : J.matchesFamily.assembled.{u,v}.obj (SmoothRep.pullback b (SmoothRep.of σ hs))) :
    (J.images M S b hs a c src label parts).total x = (J.terminal I B R hR).comparison x :=
  (J.operator.asTerminal_apply I B R hR (J.natural J) x).symm

end AssembledComparison
end Langlands.Endoscopy.CoTempered.RationalRealization
