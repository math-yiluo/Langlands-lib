import Langlands.Endoscopy.CoTempered.RationalRestrictionRank
import Langlands.Endoscopy.CoTempered.RationalTerminalModel
import Langlands.Endoscopy.CoTempered.RationalAubertDualIso

/-! # Opposite induction with the assigned full Levi coefficient -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open Aubert.General Aubert.General.RationalPointFamily Aubert.Twisted Aubert.Twisted.IndexTwo

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

section
variable {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {D : IndexTwo H}

/-- Identify the signed terminal quotient with the chosen target at one
cuspidal series rank on restriction. -/
structure FullComparison (E : RationalRealization F H) (C : D.TerminalData E.chart.Roots)
    (t : ℕ) (A X : SmoothRep.{0,u,max (u+1) v} ℂ G) where
  matchesFamily : E.Matches C.family
  rank : E.restrictionRank.{u,v} t A
  iso : (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj A ≅ X

namespace FullComparison
variable {E : RationalRealization F H} {C : D.TerminalData E.chart.Roots}
    {t : ℕ} {A X A' X' : SmoothRep.{0,u,max (u+1) v} ℂ G}
    (J : E.FullComparison C t A X) (J' : E.FullComparison C t A' X')

def operator : TerminalOperatorModel H.subtype (SmoothRep.finiteLengthProperty H)
    E.aubertAction.{u,v} (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)) 1
    X.representation A.representation :=
  J.matchesFamily.operator t J.rank.1 J.rank.2 J.iso

theorem natural (f : A.representation.IntertwiningMap A'.representation) :
    J.operator.Natural J'.operator f :=
  J.matchesFamily.operator_natural t J.rank.1 J.rank.2 J.iso J'.rank.1 J'.rank.2 J'.iso f

/-- The transport through the connected comparison is the restriction of
a full intertwiner for every map, including maps mixing the two supports. -/
theorem restrict_transport (f : A.representation.IntertwiningMap A'.representation) :
    dualMap E.aubertAction J.operator.comparison J'.operator.comparison
        (restrictHom (SmoothRep.finiteLengthProperty H) H.subtype
          J.operator.source J.operator.belongs J'.operator.source J'.operator.belongs f) =
      restrictHom (SmoothRep.finiteLengthProperty H) H.subtype
        J.operator.smooth J.operator.mem J'.operator.smooth J'.operator.mem
        (J.operator.transport J'.operator f) :=
  J.operator.restrict_transport J'.operator f (J.natural J' f)

variable [E.aubertAction.{u,v}.Faithful]
    {L : Type u} [Group L] [TopologicalSpace L]
    {QL : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ L)}
    (I : QL.FullSubcategory ⥤ (SmoothRep.finiteLengthProperty.{u,max (u+1) v} H).FullSubcategory)
    [I.Additive] [I.Linear ℂ]
    (B : X.representation.IntertwiningMap X.representation)
    (R : A.representation.IntertwiningMap A.representation) (hR : Function.Bijective R)

def model : AubertModel.{u,max (u+1) v,u} X.representation B A.representation R :=
  J.operator.model I B R hR (J.natural J)

theorem fullEndomorphisms : (J.model I B R hR).FullEndomorphisms :=
  J.operator.fullEndomorphisms I B R hR (J.natural J) inferInstance

def terminal : (J.model I B R hR).TerminalComparison A.isSmooth
    (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)) :=
  J.operator.asTerminal I B R hR (J.natural J)

theorem terminal_apply
    (x : (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj A) :
    (J.terminal I B R hR).comparison x = SmoothRep.equivOfIso J.iso x := by
  exact J.operator.asTerminal_apply I B R hR (J.natural J) x

end FullComparison
end

namespace OppositeChart
variable [LocallyCompactSpace G] [NonarchimedeanGroup G] {K : OpenSubgroup G}
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup] {M : Subgroup G}
    {D : IndexTwo K.toSubgroup} {E : RationalRealization F K.toSubgroup}
    {R Q : IndexTwo.Parabolic K M} (P : E.OppositeChart R Q)
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family) (t : ℕ)
    (h : RationalAubertOppositeInductionStatement.{u,v})
    {A X : SmoothRep.{0,u,max (u+1) v} ℂ M}

/-- The Levi lies in the identity component. Use the assigned ordinary
dual on that Levi and both supports in the full group. -/
def insideAssigned (hM : M ≤ K.toSubgroup) (r : P.insideRank.{u,v} t hM A)
    (d : (P.insideLevi hM).IsAubertDual A X) :
    E.FullComparison.{u,v} C t (R.ind A) (Q.ind X) where
  matchesFamily := m
  rank := P.inside_restrictionRank m hM r
  iso := (P.insideIso m t hM h).app ⟨A,r⟩ ≪≫
    (normalizedInductionFunctor Q.dec Q.closed).mapIso
      ((P.insideLevi hM).iso_of_isAubertDual d).some

variable (hε : D.ε ∈ M)
    {B Y : SmoothRep.{0,u,max (u+1) v} ℂ (K.toSubgroup.subgroupOf M)}

/-- Only the ambient induced support needs a rank. There is no choice of
terminal degree or orientation on the disconnected Levi here. -/
def pairAssigned
    (S : (D.levi M hε).SupportModel A.representation B.representation)
    (U : (D.levi M hε).SupportModel X.representation Y.representation)
    (r : P.data.inductionRank.{u,v} (leviIntersection K.toSubgroup M) t B)
    (d : P.pairLevi.IsAubertDual B Y) :
    E.FullComparison.{u,v} C t (R.ind A) (Q.ind X) where
  matchesFamily := m
  rank := m.restrictionRank_of_pair (A := R.ind A) (B := R.ind₀ B)
    (R.inducedPair D hε (A := A) (B := B) S)
    (P.data.induction_preservesFiniteLength.{u,v} _
      (SmoothRep.pullbackFunctor_preservesFiniteLength (leviIntersection K.toSubgroup M) B r.1))
    r.2
  iso := C.compareIso.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)
    (A := R.ind A) (B := R.ind₀ B) (X := Q.ind X) (Y := Q.ind₀ Y)
    (R.inducedPair D hε (A := A) (B := B) S) (Q.inducedPair D hε (A := X) (B := Y) U)
    ((P.data.terminalOpposite (leviIntersection K.toSubgroup M) m t h).app ⟨B,r⟩ ≪≫
      Q.ind₀Functor.mapIso (P.pairLevi.iso_of_isAubertDual d).some)

/-- Reducible restriction of both full irreducibles. The connected duality
relation specifies which constituents to match. -/
def restrictionAssigned (hA : A.IsIrreducible) (hX : X.IsIrreducible)
    (S : Subrepresentation (A.representation.comp (K.toSubgroup.subgroupOf M).subtype))
    (hn : S ≠ ⊥) (hp : S ≠ ⊤)
    (U : Subrepresentation (X.representation.comp (K.toSubgroup.subgroupOf M).subtype))
    (un : U ≠ ⊥) (up : U ≠ ⊤)
    (r : P.data.inductionRank.{u,v} (leviIntersection K.toSubgroup M) t (firstObject (A := A) S))
    (d : P.pairLevi.IsAubertDual (firstObject (A := A) S) (firstObject (A := X) U)) :
    E.FullComparison.{u,v} C t (R.ind A) (Q.ind X) :=
  P.pairAssigned m t h hε (A := A) (B := firstObject (A := A) S)
    (X := X) (Y := firstObject (A := X) U)
    ((D.levi M hε).restrictionPair hA S hn hp)
    ((D.levi M hε).restrictionPair hX U un up) r d

end OppositeChart
end Langlands.Endoscopy.CoTempered.RationalRealization
