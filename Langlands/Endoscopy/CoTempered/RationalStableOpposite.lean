import Langlands.Endoscopy.CoTempered.RationalInducedSupport
import Langlands.Representation.Aubert.Twisted.StableInduction

/-! # The connected comparison for a stable Levi constituent -/

noncomputable section
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open Aubert.General Aubert.General.RationalPointFamily Aubert.Twisted Aubert.Twisted.IndexTwo

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

section
variable {H : Subgroup G} {Q : ObjectProperty (SmoothRep.{0,u,v} ℂ H)}
    {D : Q.FullSubcategory ⥤ Q.FullSubcategory}
    {A X : SmoothRep.{0,u,v} ℂ G}
    {a : Q (SmoothRep.restrictSubgroup H A)} {x : Q (SmoothRep.restrictSubgroup H X)}
    (e : D.obj ⟨SmoothRep.restrictSubgroup H A, a⟩ ≅ ⟨SmoothRep.restrictSubgroup H X, x⟩)
    (f : A.representation.IntertwiningMap A.representation) (hf : Function.Bijective f)

private def lifted :
    (⟨SmoothRep.restrictSubgroup H A, a⟩ : Q.FullSubcategory) ≅
      (⟨SmoothRep.restrictSubgroup H A, a⟩ : Q.FullSubcategory) :=
  ObjectProperty.isoMk _ ((SmoothRep.restrictSubgroupFunctor H).mapIso
    (SmoothRep.mkIso (A := A) (B := A) (f.ofBijective hf)))

private def transported : X ≃ₗ[ℂ] X :=
  (SmoothRep.equivOfIso (Q.ι.mapIso (e.symm ≪≫ D.mapIso
    (lifted (H := H) (A := A) (Q := Q) (a := a) f hf) ≪≫ e))).toLinearEquiv

private theorem transported_apply (y : X) :
    transported (A := A) (X := X) e f hf y =
      SmoothRep.hom (dualMap D e e (restrictHom Q H.subtype
        (SmoothRep.restrictSubgroup H A).isSmooth a
        (SmoothRep.restrictSubgroup H A).isSmooth a f)).hom y := rfl
end

section
variable {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H] {D : IndexTwo H}

/-- The actual comparison on the identity component, before evaluating the
effect of the outside involution. -/
structure RestrictedComparison (E : RationalRealization F H) (C : D.TerminalData E.chart.Roots)
    (t : ℕ) (A X : SmoothRep.{0,u,max (u+1) v} ℂ G) where
  matchesFamily : E.Matches C.family
  rank : E.restrictionRank.{u,v} t A
  iso : SmoothRep.restrictSubgroup H
      ((C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj A) ≅
    SmoothRep.restrictSubgroup H X

namespace RestrictedComparison
variable {E : RationalRealization F H} {C : D.TerminalData E.chart.Roots}
    {t : ℕ} {A X : SmoothRep.{0,u,max (u+1) v} ℂ G}
    (J : E.RestrictedComparison.{u,v} C t A X)

local notation "res" => SmoothRep.restrictSubgroup H

/-- The terminal representation provides a reference full target. -/
def reference : E.FullComparison.{u,v} C t A
    ((C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj A) where
  matchesFamily := J.matchesFamily
  rank := J.rank
  iso := Iso.refl _

include J in
theorem target_finite : (res X).HasFiniteLength :=
  SmoothRep.hasFiniteLength_of_iso J.iso J.reference.operator.mem

def comparison : E.aubertAction.{u,v}.obj ⟨res A, J.rank.1⟩ ≅
    (⟨res X, J.target_finite⟩ : (SmoothRep.finiteLengthProperty.{u,max (u+1) v} H).FullSubcategory) :=
  ObjectProperty.isoMk _ (SmoothRep.mkIso
    (J.reference.operator.ident.symm.trans (SmoothRep.equivOfIso J.iso)))

variable [E.aubertAction.{u,v}.Faithful]
    {L : Type u} [Group L] [TopologicalSpace L]
    {QL : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ L)}
    (I : QL.FullSubcategory ⥤
      (SmoothRep.finiteLengthProperty.{u,max (u+1) v} H).FullSubcategory)
    [I.Additive] [I.Linear ℂ]
    (B : X.representation.IntertwiningMap X.representation)
    (R : A.representation.IntertwiningMap A.representation) (hR : Function.Bijective R)

/-- The model uses only the connected comparison and makes no sign choice. -/
def model : AubertModel.{u,max (u+1) v,u} X.representation B A.representation R where
  H := H
  L := L
  restrict := H.subtype
  Q := SmoothRep.finiteLengthProperty H
  QL := QL
  smooth := (res X).isSmooth
  mem := J.target_finite
  temperedSmooth := (res A).isSmooth
  temperedMem := J.rank.1
  D := E.aubertAction
  I := I
  «ι» := J.comparison
  B := transported (A := A) (X := X) J.comparison R hR
  transports := transported_apply (A := A) (X := X) J.comparison R hR

/-- The terminal comparison for this model is natural on all full-group maps. -/
def terminal : (J.model I B R hR).TerminalComparison A.isSmooth
    (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)) where
  ident := J.reference.operator.ident
  natural := J.reference.natural J.reference

theorem terminal_apply (x :
    (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj A) :
    (J.terminal I B R hR).comparison x = SmoothRep.equivOfIso J.iso x := by
  change SmoothRep.equivOfIso J.iso
    (J.reference.operator.ident.symm (J.reference.operator.ident x)) = _
  rw [Representation.Equiv.symm_apply_apply]

end RestrictedComparison
end

namespace OppositeChart
variable [LocallyCompactSpace G] [NonarchimedeanGroup G] {K : OpenSubgroup G}
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup] {M : Subgroup G}
    {D : IndexTwo K.toSubgroup} {E : RationalRealization F K.toSubgroup}
    {R Q : IndexTwo.Parabolic K M} (P : E.OppositeChart R Q)
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)
    (h : RationalAubertOppositeInductionStatement.{u,v})
    (hε : D.ε ∈ M) {A X : SmoothRep.{0,u,max (u+1) v} ℂ M}

local notation "resM" => SmoothRep.restrictSubgroup (K.toSubgroup.subgroupOf M)
local notation "res" => SmoothRep.restrictSubgroup K.toSubgroup

include hε in
theorem stable_restrictionRank {t : ℕ}
    (r : P.data.inductionRank.{u,v} (leviIntersection K.toSubgroup M) t (resM A)) :
    E.restrictionRank.{u,v} t (R.ind A) := by
  let e : res (R.ind A) ≅ R.ind₀ (resM A) := R.stableIso D hε A
  have f : (R.ind₀ (resM A)).HasFiniteLength :=
    P.data.induction_preservesFiniteLength.{u,v} _
      (SmoothRep.pullbackFunctor_preservesFiniteLength (leviIntersection K.toSubgroup M) _ r.1)
  exact ⟨SmoothRep.hasFiniteLength_of_iso e.symm f,
    rank_of_injection r.2 (SmoothRep.equivOfIso e).toIntertwiningMap
      (SmoothRep.equivOfIso e).injective⟩

/-- Compare the two full inductions on restriction using the connected
opposite-induction isomorphism at the prescribed rank. -/
def stableAtRank {t : ℕ}
    (r : P.data.inductionRank.{u,v} (leviIntersection K.toSubgroup M) t (resM A))
    (d : P.pairLevi.aubertFunctor.{u,v}.obj (resM A) ≅ resM X) :
    E.RestrictedComparison.{u,v} C t (R.ind A) (Q.ind X) where
  matchesFamily := m
  rank := P.stable_restrictionRank hε r
  iso := (C.restriction.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).app (R.ind A) ≪≫
    (C.connected.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).mapIso (R.stableIso D hε A) ≪≫
    (P.data.terminalOpposite (leviIntersection K.toSubgroup M) m t h).app ⟨resM A,r⟩ ≪≫
    Q.ind₀Functor.mapIso d ≪≫ (Q.stableIso D hε X).symm

/-- When the restricted Levi coefficient is in a cuspidal series, the
connected duality relation supplies both the degree and the Levi isomorphism. -/
def stableComparison (d : P.pairLevi.IsAubertDual (resM A) (resM X)) :
    Σ t, E.RestrictedComparison.{u,v} C t (R.ind A) (Q.ind X) :=
  let r := P.data.rankOfIrreducible.{u,v} (leviIntersection K.toSubgroup M)
    (resM A) d.irreducible_left
  ⟨r.val, P.stableAtRank m h hε (A := A) (X := X) r.property (P.pairLevi.iso_of_isAubertDual d).some⟩

end OppositeChart
end Langlands.Endoscopy.CoTempered.RationalRealization
