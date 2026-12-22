import Langlands.Representation.Aubert.General.RationalInductionRank
import Langlands.Endoscopy.CoTempered.RationalAssignedImages

/-! # Determining the ambient terminal degree from a Levi coefficient -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open GroupScheme Langlands.Endoscopy.Classification Aubert.General Aubert.General.RationalPointFamily
  Aubert.Twisted Aubert.Twisted.IndexTwo

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

theorem IsAubertDual.irreducible_left {E : RationalRealization F G}
    {A X : SmoothRep.{0,u,max (u+1) v} ℂ G} (d : E.IsAubertDual A X) :
    A.IsIrreducible := by
  obtain ⟨_, hs, _⟩ := d
  exact (SmoothRep.isIrreducible_pullbackFunctor_obj_iff E.equiv A).mp hs.1

namespace OppositeParabolicData
variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {E : RationalRealization F G} (P : E.OppositeParabolicData)
    {Z : Type u} [Group Z] [TopologicalSpace Z] (e : P.M ≃ₜ* Z)

/-- Inducting an irreducible coefficient in arbitrary Levi coordinates
gives a single ambient rank. -/
def rankOfIrreducible (A : SmoothRep.{0,u,max (u+1) v} ℂ Z) (ha : A.IsIrreducible) :
    {t : ℕ // P.inductionRank.{u,v} e t A} := by
  let B := SmoothRep.pullback e A
  let W := SmoothRep.pullback P.leviEquiv B
  have hb : B.IsIrreducible := (SmoothRep.isIrreducible_pullbackFunctor_obj_iff e A).mpr ha
  have hw : W.IsIrreducible :=
    (SmoothRep.isIrreducible_pullbackFunctor_obj_iff P.leviEquiv B).mpr hb
  let X := (canonicalStandardInductionFunctor.{u,max (u+1) v} E.chart.reductive E.chart.i
    E.chart.ν E.chart.maximal E.chart.generic P.K).obj W
  let I := standardInductionSupport.{u,v} E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic P.K W hw
  have c : P.inductionFunctor.{u,v}.obj B ≅ SmoothRep.pullback E.equiv.symm X :=
    P.inductionFunctor.mapIso ((SmoothRep.pullbackEquivalence P.leviEquiv).unitIso.app B) ≪≫
      (P.inductionChartIso.{u,v}.app W).symm
  have f : E.rep (P.inductionFunctor.{u,v}.obj B) ≅ X :=
    (SmoothRep.pullbackFunctor E.equiv).mapIso c ≪≫
      (SmoothRep.pullbackEquivalence E.equiv).counitIso.app X
  refine ⟨I.val.card, SmoothRep.hasFiniteLength_of_isIrreducible ha, ?_⟩
  intro π hπ h
  exact I.property.2 π hπ (SmoothRep.IsSubquotient.of_iso_right h f)

end OppositeParabolicData

namespace OppositeChart
variable [LocallyCompactSpace G] [NonarchimedeanGroup G] {K : OpenSubgroup G}
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup] {M : Subgroup G}
    {D : IndexTwo K.toSubgroup} {E : RationalRealization F K.toSubgroup}
    {R Q : IndexTwo.Parabolic K M} (P : E.OppositeChart R Q)
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)
    (h : RationalAubertOppositeInductionStatement.{u,v})
    {A X : SmoothRep.{0,u,max (u+1) v} ℂ M}

/-- The connected Levi case with the terminal rank supplied by induction. -/
def insideComparison (hM : M ≤ K.toSubgroup) (d : (P.insideLevi hM).IsAubertDual A X) :
    Σ t, E.FullComparison.{u,v} C t (R.ind A) (Q.ind X) :=
  let r := P.data.rankOfIrreducible.{u,v} (subgroupOfContinuousEquiv hM) A d.irreducible_left
  ⟨r.val, P.insideAssigned m r.val h hM r.property d⟩

variable (hε : D.ε ∈ M)
    {B Y : SmoothRep.{0,u,max (u+1) v} ℂ (K.toSubgroup.subgroupOf M)}

/-- For two exchanged supports, a duality assignment on one support
determines the comparison on the whole induced representation. -/
def pairComparison
    (S : (D.levi M hε).SupportModel A.representation B.representation)
    (U : (D.levi M hε).SupportModel X.representation Y.representation)
    (d : P.pairLevi.IsAubertDual B Y) :
    Σ t, E.FullComparison.{u,v} C t (R.ind A) (Q.ind X) :=
  let r := P.data.rankOfIrreducible.{u,v} (leviIntersection K.toSubgroup M) B d.irreducible_left
  ⟨r.val, P.pairAssigned m r.val h hε (A := A) (B := B) (X := X) (Y := Y) S U r.property d⟩

/-- For irreducible full coefficients with reducible restrictions, one
matched pair of nonzero proper subrepresentations suffices. -/
def restrictionComparison (hA : A.IsIrreducible) (hX : X.IsIrreducible)
    (S : Subrepresentation (A.representation.comp (K.toSubgroup.subgroupOf M).subtype))
    (hn : S ≠ ⊥) (hp : S ≠ ⊤)
    (U : Subrepresentation (X.representation.comp (K.toSubgroup.subgroupOf M).subtype))
    (un : U ≠ ⊥) (up : U ≠ ⊤)
    (d : P.pairLevi.IsAubertDual (firstObject (A := A) S) (firstObject (A := X) U)) :
    Σ t, E.FullComparison.{u,v} C t (R.ind A) (Q.ind X) :=
  P.pairComparison m h hε (A := A) (B := firstObject (A := A) S)
    (X := X) (Y := firstObject (A := X) U)
    ((D.levi M hε).restrictionPair hA S hn hp)
    ((D.levi M hε).restrictionPair hX U un up) d

end OppositeChart
end Langlands.Endoscopy.CoTempered.RationalRealization
