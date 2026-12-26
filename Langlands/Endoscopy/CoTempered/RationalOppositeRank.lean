import Langlands.Endoscopy.CoTempered.RationalPairedSeries
import Langlands.Endoscopy.CoTempered.RationalAssignedOpposite
import Langlands.Representation.Aubert.Twisted.StableChart
import Langlands.Representation.Aubert.Twisted.RankMateIso

/-! # The rank of the restricted full induction in either direction -/

noncomputable section
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open GroupScheme Aubert.General Aubert.General.RationalPointFamily Aubert.Twisted Aubert.Twisted.IndexTwo

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

theorem restrictionRank_iff_chart {H : Subgroup G} (E : RationalRealization F H)
    (t : ℕ) (A : SmoothRep.{0,u,max (u+1) v} ℂ G) :
    E.restrictionRank.{u,v} t A ↔
      rationalFiniteRank.{u,v} E.chart.reductive E.chart.i E.chart.ν E.chart.maximal E.chart.generic t
        ((chartRestriction E.equiv).obj A) := by
  constructor
  · exact fun h => ⟨SmoothRep.pullbackFunctor_preservesFiniteLength E.equiv _ h.1, h.2⟩
  · intro h
    refine ⟨?_, h.2⟩
    exact SmoothRep.hasFiniteLength_of_iso
      ((SmoothRep.pullbackEquivalence E.equiv).unitIso.app (SmoothRep.restrictSubgroup H A)).symm
      (SmoothRep.pullbackFunctor_preservesFiniteLength E.equiv.symm _ h.1)

namespace OppositeChart
variable {K : OpenSubgroup G} {M : Subgroup G} {E : RationalRealization F K.toSubgroup}
    {R Q : IndexTwo.Parabolic K M} (P : E.OppositeChart R Q)
    {t : ℕ} {A : SmoothRep.{0,u,max (u+1) v} ℂ M}
    (hA : P.pairLevi.restrictionRank.{u,v} t A)

include hA in
theorem rank_le [Nontrivial A] : t ≤ P.s.card := by
  by_contra! h
  have lt : Nat.card P.pairLevi.chart.Roots < t := by
    rw [Nat.card_eq_fintype_card]
    exact lt_of_eq_of_lt P.data.levi_card h
  have hs : Subsingleton A :=
    rationalAubertRank_zero_of_lt.{u,v} P.pairLevi.chart.reductive P.pairLevi.chart.i
      P.pairLevi.chart.ν P.pairLevi.chart.maximal P.pairLevi.chart.generic t
      ((chartRestriction P.pairLevi.equiv).obj A) hA.2 lt
  exact (not_nontrivial_iff_subsingleton.mpr hs) inferInstance

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    {D : IndexTwo K.toSubgroup} (hε : D.ε ∈ M)

local notation "bK" => leviRationalPointHomeomorph E.chart.i E.chart.ν P.s
local notation "c" => IndexTwo.Parabolic.chartLevi (M := M) E.equiv bK P.pointM
local notation "L" => Standard.leviScheme E.chart.i E.chart.ν (rootSet E.chart.i E.chart.ν P.s)

include hε hA in
theorem oppositeRestrictionRank : E.restrictionRank.{u,v} t (Q.ind A) := by
  let : AlgebraicGeometry.IsAffineHom (L).X.hom := P.pairLevi.chart.affineHom
  let : TopologicalSpace (L).rationalPoints := P.pairLevi.chart.top
  let d := opposite_isSemidirectDecomposition E.chart.i E.chart.ν standardCocharacter
    E.chart.reductive E.chart.maximal E.chart.generic P.s P.ζ P.standard
  have hc := isClosed_oppositeUnipotent_localField E.chart.i P.ζ
  let e := Q.stableChartIso.{u,max (u+1) v} D hε d hc E.equiv bK P.pointQ P.pointM P.pointV A
  have h := (P.pairLevi.restrictionRank_iff_chart.{u,v} t A).mp hA
  have r := rationalOppositeInduction_finiteRank.{u,v} E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic P.s P.ζ P.standard t ((chartRestriction c).obj A) h
  apply (E.restrictionRank_iff_chart.{u,v} t _).mpr
  have step := rationalFiniteRank_of_iso.{u,v} E.chart.reductive E.chart.i E.chart.ν E.chart.maximal
    E.chart.generic t e.symm
  refine step ?_
  with_reducible_and_instances exact r

include hε hA in
theorem standardRestrictionRank : E.restrictionRank.{u,v} t (R.ind A) := by
  let : AlgebraicGeometry.IsAffineHom (L).X.hom := P.pairLevi.chart.affineHom
  let : TopologicalSpace (L).rationalPoints := P.pairLevi.chart.top
  let d := isSemidirectDecomposition_of_standardCocharacterStatement E.chart.i E.chart.ν
    standardCocharacter E.chart.reductive E.chart.maximal E.chart.generic P.s
  have hc := canonicalStandardUnipotent_isClosed E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic P.s
  let e := R.stableChartIso.{u,max (u+1) v} D hε d hc E.equiv bK P.pointP P.pointM P.pointU A
  have h := (P.pairLevi.restrictionRank_iff_chart.{u,v} t A).mp hA
  have r := rationalStandardInduction_finiteRank.{u,v} E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic P.s t ((chartRestriction c).obj A) h
  apply (E.restrictionRank_iff_chart.{u,v} t _).mpr
  have step := rationalFiniteRank_of_iso.{u,v} E.chart.reductive E.chart.i E.chart.ν E.chart.maximal
    E.chart.generic t e.symm
  refine step ?_
  with_reducible_and_instances exact r

/-- Package a terminal isomorphism on the opposite induction using the rank
of its coefficient on the connected Levi. -/
def oppositeComparison {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)
    {X : SmoothRep.{0,u,max (u+1) v} ℂ G}
    (e : (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj (Q.ind A) ≅ X) :
    E.FullComparison.{u,v} C t (Q.ind A) X :=
  ⟨m, P.oppositeRestrictionRank.{u,v} hA hε, e⟩

end OppositeChart
end Langlands.Endoscopy.CoTempered.RationalRealization
