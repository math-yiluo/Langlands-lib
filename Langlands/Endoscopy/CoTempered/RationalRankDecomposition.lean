import Langlands.Endoscopy.CoTempered.RationalRankParts
import Langlands.Representation.Aubert.General.BlockAssembly

/-! # The full terminal functor assembled over all restriction ranks -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open Aubert.Twisted Aubert.Twisted.IndexTwo SmoothRep

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    {H : Subgroup G} (E : RationalRealization F H)

/-- The possible cardinalities of cuspidal support in the connected chart. -/
abbrev RankIndex := Fin (Fintype.card E.chart.Roots + 1)

/-- The rank condition on the restriction, without a length constraint. -/
def rankBlock (i : E.RankIndex) : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ G) :=
  fun A => E.rankProperty.{u,v} i.val (restrictSubgroup H A)

variable {E} {A B : SmoothRep.{0,u,max (u+1) v} ℂ G}

theorem rankBlock_disjoint {i j : E.RankIndex} (hne : i ≠ j)
    (ha : E.rankBlock.{u,v} i A) (hb : E.rankBlock.{u,v} j B)
    (π : SmoothRep.{0,u,max (u+1) v} ℂ G) (hπ : π.IsIrreducible)
    (h₁ : IsSubquotient π A) (h₂ : IsSubquotient π B) : False := by
  let X := E.rep (restrictSubgroup H π)
  let : Nontrivial X := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.representation.asModule
  obtain ⟨σ, hσ, hs⟩ := exists_isIrreducible_isSubquotient_of_nontrivial X
  obtain ⟨I, hi, hI⟩ := ha σ hσ (smoothSubquotientTransitivity ℂ _ _ X _ hs
    ((h₁.restrictSubgroup H).pullback E.equiv))
  obtain ⟨J, hj, hJ⟩ := hb σ hσ (smoothSubquotientTransitivity ℂ _ _ X _ hs
    ((h₂.restrictSubgroup H).pullback E.equiv))
  have e := E.chart.series_card_eq.{u,v} (A := σ) (B := σ) hI hJ
    (fun _ => LinearEquiv.refl ℂ _)
  exact hne (Fin.ext (hi.symm.trans (e.trans hj)))

variable [LocallyCompactSpace H] [NonarchimedeanGroup H] {D : IndexTwo H}
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)

include m in
/-- Direct sum decomposition of the full category by restriction rank. -/
theorem Matches.rankDecomposition : Renard.IsCategoryDecomposition E.rankBlock.{u,v} := by
  classical
  constructor
  · intro X
    let W (i : E.RankIndex) := m.rankPart.{u,v} X i.val
    let Y (i : E.RankIndex) := SmoothRep.subrepresentation X (W i)
    have hY (i) : E.rankBlock.{u,v} i (Y i) := m.rankPart_rank X i.val
    refine ⟨Y, fun i => SmoothRep.subtype X (W i), hY, ⟨cofanIsColimitOfBijective Y _ ?_⟩⟩
    have hind := iSupIndep_of_no_common_irreducibleSubquotient (A := X) W
      (fun i j h => rankBlock_disjoint h (hY i) (hY j))
    have htop : (⨆ i, (W i).toSubmodule) = ⊤ :=
      rankSpace_spans.{u,v} E (restrictSubgroup H X)
    exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  · intro i j h X Y hX hY f
    have e := rank_hom_zero hX hY (fun e => h (Fin.ext e)) ((restrictSubgroupFunctor H).map f)
    ext x
    exact congrArg (fun k : restrictSubgroup H X ⟶ restrictSubgroup H Y => hom k x) e

/-- The signed terminal functor of the degree dictated by a single rank. -/
abbrev rankTerminal (C : D.TerminalData E.chart.Roots) (i : E.RankIndex) :=
  C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - i.val)

/-- Form the product of the full terminal quotients of the individual blocks. -/
def Matches.assembled : SmoothRep.{0,u,max (u+1) v} ℂ G ⥤ SmoothRep.{0,u,max (u+1) v} ℂ G :=
  blockAssembly m.rankDecomposition.{u,v} (rankTerminal.{u,v} (E := E) C)

instance Matches.assembled_additive : m.assembled.{u,v}.Additive := by
  unfold Matches.assembled
  infer_instance

instance Matches.assembled_linear : m.assembled.{u,v}.Linear ℂ := by
  unfold Matches.assembled
  infer_instance

/-- Evaluation on a pure rank recovers precisely its full terminal quotient. -/
def Matches.assembledIso (i : E.RankIndex) (hA : E.rankBlock.{u,v} i A) :
    m.assembled.{u,v}.obj A ≅ (rankTerminal.{u,v} C i).obj A :=
  blockAssemblyIso i m.rankDecomposition.{u,v} (rankTerminal.{u,v} (E := E) C) hA

theorem Matches.assembledIso_natural (i : E.RankIndex) (hA : E.rankBlock.{u,v} i A)
    (hB : E.rankBlock.{u,v} i B) (f : A ⟶ B) :
    m.assembled.{u,v}.map f ≫ (m.assembledIso i hB).hom =
      (m.assembledIso i hA).hom ≫ (rankTerminal.{u,v} C i).map f :=
  blockAssemblyIso_natural i m.rankDecomposition.{u,v} (rankTerminal.{u,v} (E := E) C) hA hB f

theorem Matches.block_restrictionRank (i : E.RankIndex) (hA : A.HasFiniteLength) :
    E.restrictionRank.{u,v} i.val (blockObject m.rankDecomposition.{u,v} i A) := by
  let := D.normal
  let := D.finiteIndex
  exact ⟨restrictSubgroup_preservesFiniteLength H _
    (blockFunctor_preservesFiniteLength m.rankDecomposition.{u,v} i A hA),
    blockObject_mem m.rankDecomposition.{u,v} i A⟩

end Langlands.Endoscopy.CoTempered.RationalRealization
