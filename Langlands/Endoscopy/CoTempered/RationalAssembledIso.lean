import Langlands.Endoscopy.CoTempered.RationalRankDecomposition
import Langlands.Representation.Aubert.General.BlockComparison

/-! # Restriction and induction for full terminal quotients on several ranks -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
universe u v a b

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open Aubert.Twisted Aubert.Twisted.IndexTwo SmoothRep

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    {H : Subgroup G} {E : RationalRealization F H}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {D : IndexTwo H}
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)

/-- Evaluate the assembled functor along a family landing in one rank. -/
def Matches.assembledOn {Z : Type a} [Category.{b} Z] (i : E.RankIndex)
    (U : Z ⥤ SmoothRep.{0,u,max (u+1) v} ℂ G) (r : ∀ X, E.rankBlock.{u,v} i (U.obj X)) :
    U ⋙ m.assembled.{u,v} ≅ U ⋙ rankTerminal.{u,v} C i :=
  NatIso.ofComponents (fun X => m.assembledIso i (r X))
    (fun {X Y} f => m.assembledIso_natural i (r X) (r Y) (U.map f))

/-- Assemble comparisons given on subcategories containing the indicated blocks. -/
def glueComparisons {Z : Type a} [Category.{b} Z] [Preadditive Z]
    {I : Type*} [Fintype I] [DecidableEq I]
    {P : I → ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ G)}
    (p : Renard.IsCategoryDecomposition P)
    (U V : SmoothRep.{0,u,max (u+1) v} ℂ G ⥤ Z) [U.Additive] [V.Additive]
    (Q : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ G))
    (S : I → ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ G))
    (h : ∀ i (X : Q.FullSubcategory), S i (blockObject p i X.obj))
    (e : ∀ i, (S i).ι ⋙ U ≅ (S i).ι ⋙ V) : Q.ι ⋙ U ≅ Q.ι ⋙ V :=
  glueBlockIsos p U V Q (fun X i => (e i).app ⟨_, h i X⟩)
    (fun {X Y} f i => (e i).hom.naturality
      (ObjectProperty.homMk (X := ⟨_, h i X⟩) (Y := ⟨_, h i Y⟩) ((blockFunctor p i).map f.hom)))

local notation "res" => restrictSubgroupFunctor H

/-- On each block the restriction of the assembled functor has the ordinary
rational Aubert comparison, with the same comparison of terminal quotients. -/
def Matches.assembledRestrictionBlock (i : E.RankIndex) :
    (E.rankBlock.{u,v} i).ι ⋙ m.assembled.{u,v} ⋙ res ≅
      (E.rankBlock.{u,v} i).ι ⋙ res ⋙ E.aubertFunctor.{u,v} :=
  let U := (E.rankBlock.{u,v} i).ι
  let V := (E.rankProperty.{u,v} i.val).lift (U ⋙ res) (fun X => X.property)
  Functor.isoWhiskerRight (m.assembledOn i U (fun X => X.property)) (res) ≪≫
    Functor.isoWhiskerLeft U (C.restriction.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - i.val)) ≪≫
    Functor.isoWhiskerLeft V (m.rankIso.{u,v} i.val)

/-- Restriction to the connected subgroup on arbitrary smooth objects and maps. -/
def Matches.assembledRestriction :
    m.assembled.{u,v} ⋙ res ≅ res ⋙ E.aubertFunctor.{u,v} := by
  let : (restrictSubgroupFunctor.{u,max (u+1) v} H).Additive := ⟨by intros; rfl⟩
  let Q : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ G) := fun _ => True
  let e := glueComparisons.{u,v} m.rankDecomposition.{u,v} (m.assembled.{u,v} ⋙ res)
    (res ⋙ E.aubertFunctor.{u,v}) Q E.rankBlock.{u,v}
    (fun i X => blockObject_mem _ i X.obj) m.assembledRestrictionBlock.{u,v}
  exact Functor.isoWhiskerLeft (Q.lift (𝟭 _) (fun _ => trivial)) e

variable {M : Type u} [Group M] [TopologicalSpace M] {N : Subgroup M}
    [LocallyCompactSpace N] [NonarchimedeanGroup N] {L : RationalRealization F N}
    {D' : IndexTwo N} {W : D'.TerminalData L.chart.Roots} (l : L.Matches W.family)

/-- Assemble a family of comparisons from opposite to standard induction.
The functor `J` may include the exterior character twist. -/
def Matches.assembledInduction
    (I J : SmoothRep.{0,u,max (u+1) v} ℂ M ⥤ SmoothRep.{0,u,max (u+1) v} ℂ G)
    [I.Additive] [J.Additive] (j : L.RankIndex → E.RankIndex)
    (r : ∀ i X, L.restrictionRank.{u,v} i.val X → E.rankBlock.{u,v} (j i) (I.obj X))
    (e : ∀ i : L.RankIndex, (L.restrictionRank.{u,v} i.val).ι ⋙ I ⋙ rankTerminal.{u,v} C (j i) ≅
      (L.restrictionRank.{u,v} i.val).ι ⋙ rankTerminal.{u,v} W i ⋙ J) :
    (finiteLengthProperty.{u,max (u+1) v} M).ι ⋙ I ⋙ m.assembled.{u,v} ≅
      (finiteLengthProperty.{u,max (u+1) v} M).ι ⋙ l.assembled.{u,v} ⋙ J :=
  glueComparisons.{u,v} l.rankDecomposition.{u,v} (I ⋙ m.assembled.{u,v}) (l.assembled.{u,v} ⋙ J)
    (finiteLengthProperty M) (fun i => L.restrictionRank.{u,v} i.val)
    (fun i X => l.block_restrictionRank i X.property) (fun i =>
      let U := (L.restrictionRank.{u,v} i.val).ι
      m.assembledOn (j i) (U ⋙ I) (fun X => r i X.obj X.property) ≪≫ e i ≪≫
        Functor.isoWhiskerRight (l.assembledOn i U (fun X => X.property.2)).symm J)

end Langlands.Endoscopy.CoTempered.RationalRealization
