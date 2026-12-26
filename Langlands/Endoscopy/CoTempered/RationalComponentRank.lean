import Langlands.Endoscopy.CoTempered.RationalOppositeRank
import Langlands.Representation.Aubert.General.RationalSupportRank

/-! # Rank on the restriction of a full irreducible -/

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open Aubert.General.RationalPointFamily Aubert.Twisted Aubert.Twisted.IndexTwo

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    {H : Subgroup G} {E : RationalRealization F H}
    {A B : SmoothRep.{0,u,max (u+1) v} ℂ G}

private theorem connectedRank (E : RationalRealization F H)
    (X : SmoothRep.{0,u,max (u+1) v} ℂ H) (hX : X.IsIrreducible) :
    ∃ t, E.rankProperty.{u,v} t X := by
  let I := E.chart.seriesOfIrreducible.{u,v} (E.rep X)
    ((SmoothRep.isIrreducible_pullbackFunctor_obj_iff E.equiv X).mpr hX)
  exact ⟨I.val.card, rationalAubertSupport_rank.{u,v} E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic I.val _ I.property.support⟩

/-- A full intertwiner between two different restriction ranks must vanish,
even if it mixes the supports on restriction. -/
theorem restrictionRank_hom_zero {s t : ℕ} (ra : E.restrictionRank.{u,v} s A)
    (rb : E.restrictionRank.{u,v} t B) (hne : s ≠ t)
    (f : A.representation.IntertwiningMap B.representation) : f = 0 := by
  let g := (SmoothRep.pullbackFunctor E.equiv).map
    ((SmoothRep.restrictSubgroupFunctor H).map (SmoothRep.ofHom (A := A) (B := B) f))
  have hg : g = 0 := by
    apply SmoothRep.hom_eq_zero_of_no_common_irreducibleSubquotient
    intro π hπ ha hb
    obtain ⟨I, hi, hI⟩ := ra.2 π hπ ha
    obtain ⟨J, hj, hJ⟩ := rb.2 π hπ hb
    have e := E.chart.series_card_eq.{u,v} (A := π) (B := π) hI hJ
      (fun _ => LinearEquiv.refl ℂ _)
    exact hne (hi.symm.trans (e.trans hj))
  ext x
  have eq := congrArg (fun k : E.rep (SmoothRep.restrictSubgroup H A) ⟶
    E.rep (SmoothRep.restrictSubgroup H B) => SmoothRep.hom k x) hg
  exact eq

theorem restrictionRank_unique [Nontrivial A] {s t : ℕ}
    (ra : E.restrictionRank.{u,v} s A) (rb : E.restrictionRank.{u,v} t A) : s = t := by
  by_contra h
  have zero := restrictionRank_hom_zero ra rb h (SmoothRep.hom (𝟙 A))
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  exact hx (congrArg (fun k => k x) zero)

variable [LocallyCompactSpace H] [NonarchimedeanGroup H] {D : IndexTwo H}
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)

/-- The entire restriction of a full irreducible has one Aubert rank in
matching terminal coordinates, including when the restriction splits. -/
def Matches.irreducibleRank (hA : A.IsIrreducible) :
    {t : ℕ // E.restrictionRank.{u,v} t A} := by
  apply Classical.choice
  by_cases h : (SmoothRep.restrictSubgroup H A).IsIrreducible
  · obtain ⟨t, ht⟩ := connectedRank.{u,v} E _ h
    exact ⟨⟨t, SmoothRep.hasFiniteLength_of_isIrreducible h, ht⟩⟩
  · obtain ⟨S, hn, hp⟩ := exists_first (H := H) (ρ := A.representation) hA h
    have hi : (firstObject (A := A) S).IsIrreducible := D.irreducible_first hA S hn hp
    obtain ⟨t, ht⟩ := connectedRank.{u,v} E _ hi
    exact ⟨⟨t, m.restrictionRank_of_pair (A := A) (B := firstObject (A := A) S)
      (D.restrictionPair hA S hn hp) (SmoothRep.hasFiniteLength_of_isIrreducible hi) ht⟩⟩

end Langlands.Endoscopy.CoTempered.RationalRealization
