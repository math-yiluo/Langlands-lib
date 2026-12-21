import Langlands.Endoscopy.CoTempered.RationalAubertAction
import Langlands.Representation.Aubert.General.RationalAubertRank
import Langlands.Representation.Aubert.General.TerminalChart
import Langlands.Representation.Aubert.Twisted.TerminalFunctor

/-! # Rational Aubert duality and the signed terminal quotient at a fixed rank -/

noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
universe u v

namespace Langlands.Aubert.General.Complex.ParabolicFamily

/-- The ordinary terminal functor attached to the family. -/
abbrev terminal {ι : Type u} [Fintype ι] [LinearOrder ι] {G : Type u} [Group G]
    [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    (C : ParabolicFamily ι G) (k : ℕ) :=
  terminalFunctor.{u,u,max (u+1) v} C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono k

end Langlands.Aubert.General.Complex.ParabolicFamily

namespace Langlands.Aubert.Twisted.IndexTwo.TerminalData

/-- Forget just the outside action, retaining the same ordered roots. -/
abbrev family {ι : Type u} [LinearOrder ι] {G : Type u} [Group G] [TopologicalSpace G]
    {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {D : IndexTwo H} (C : D.TerminalData ι) : General.Complex.ParabolicFamily ι H :=
  ⟨C.P, C.M, C.U, C.dec, C.closed, C.unimod, C.anti, C.mono⟩

end Langlands.Aubert.Twisted.IndexTwo.TerminalData

namespace Langlands.Endoscopy
open scoped CategoryTheory.MonObj
open GroupScheme Langlands.Endoscopy.Classification Aubert.General Aubert.General.RationalPointFamily
  Aubert.General.StandardComplex

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

namespace Classification.LocalGroup.RationalChart
variable (R : RationalChart F)

/-- The standard rational parabolics in removed-root order. -/
def removed : Aubert.General.Complex.ParabolicFamily R.Roots R.X where
  P := removedFamily (parabolic R.i R.ν)
  M := removedFamily (levi R.i R.ν)
  U := removedFamily (unipotent R.i R.ν)
  dec s := isSemidirectDecomposition_of_standardCocharacterStatement R.i R.ν standardCocharacter
    R.reductive R.maximal R.generic (removedFamily id s)
  closed s := canonicalStandardUnipotent_isClosed R.reductive R.i R.ν R.maximal R.generic (removedFamily id s)
  unimod s := standardUnipotent_isUnimodular R.i R.ν
    (canonicalStandardUnipotent_isClosed R.reductive R.i R.ν R.maximal R.generic)
    (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement R.i R.ν
      standardCocharacter R.reductive R.maximal R.generic) (removedFamily id s)
  anti := removedFamily_antitone (standardParabolic_monotone R.i R.ν standardParabolicOrder
    R.reductive R.maximal R.generic)
  mono := removedFamily_monotone (standardUnipotent_antitone R.i R.ν standardParabolicOrder
    R.reductive R.maximal R.generic)

/-- Rank is the cardinality of a cuspidal series index for each irreducible subquotient. -/
abbrev rankProperty (t : ℕ) : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ R.X) :=
  rationalAubertRank R.reductive R.i R.ν R.maximal R.generic t

/-- Use the comparison on the whole rank, including different association classes. -/
def rankIso (t : ℕ) :
    (R.rankProperty.{u,v} t).ι ⋙ R.removed.terminal (Fintype.card R.Roots - t) ≅
      (R.rankProperty.{u,v} t).ι ⋙ R.aubertFunctor :=
  (rationalAubertRankIso.{u,v} R.reductive R.i R.ν R.maximal R.generic t).symm

end Classification.LocalGroup.RationalChart

namespace CoTempered.RationalRealization
variable {G : Type u} [Group G] [TopologicalSpace G] (R : RationalRealization F G)

/-- The rank condition in a concrete realization. -/
def rankProperty (t : ℕ) : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ G) :=
  fun A => R.chart.rankProperty t (R.rep A)

/-- The full subcategory of the finite-length category at a fixed rank. -/
def finiteRank (t : ℕ) : ObjectProperty (SmoothRep.finiteLengthProperty.{u,max (u+1) v} G).FullSubcategory :=
  fun A => R.rankProperty t A.obj

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    (C : Aubert.General.Complex.ParabolicFamily R.chart.Roots G)

/-- The standardness test in the chosen rational coordinates. -/
structure Matches : Prop where
  parabolic : ∀ s x, x ∈ R.chart.removed.P s ↔ R.equiv x ∈ C.P s
  levi : ∀ s x, x ∈ R.chart.removed.M s ↔ R.equiv x ∈ C.M s
  radical : ∀ s x, x ∈ R.chart.removed.U s ↔ R.equiv x ∈ C.U s

variable {R C} (m : R.Matches C)

/-- Turn the subgroup tests into a comparison of the actual normalized families. -/
def Matches.familyChart : Aubert.General.Complex.FamilyChart C R.chart.removed :=
  ⟨R.equiv, m.parabolic, m.levi, m.radical⟩

private def compareOnProperty {A B : Type*} [Category A] [Category B] (E : A ≌ B)
    (T : A ⥤ A) (S D : B ⥤ B) (P : ObjectProperty A) (Q : ObjectProperty B)
    (h : ∀ X, P X → Q (E.functor.obj X)) (a : T ⋙ E.functor ≅ E.functor ⋙ S)
    (b : Q.ι ⋙ S ≅ Q.ι ⋙ D) :
    P.ι ⋙ T ≅ P.ι ⋙ E.functor ⋙ D ⋙ E.inverse :=
  let L := Q.lift (P.ι ⋙ E.functor) (fun X => h _ X.property)
  Functor.isoWhiskerLeft (P.ι ⋙ T) E.unitIso ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft P.ι a) E.inverse ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft L b) E.inverse

/-- Compare the concrete terminal quotient with the rational Aubert functor on
all smooth objects of the given rank. -/
def Matches.rankIso (t : ℕ) :
    (R.rankProperty.{u,v} t).ι ⋙ C.terminal (Fintype.card R.chart.Roots - t) ≅
      (R.rankProperty.{u,v} t).ι ⋙ R.aubertFunctor :=
  let k := Fintype.card R.chart.Roots - t
  compareOnProperty (SmoothRep.pullbackEquivalence.{u,u,max (u+1) v} R.equiv)
    (C.terminal k) (R.chart.removed.terminal k) R.chart.aubertFunctor
    (R.rankProperty t) (R.chart.rankProperty t) (fun _ h => h)
    (m.familyChart.terminalIso.{u,u,max (u+1) v} k) (R.chart.rankIso.{u,v} t)

/-- The same comparison on the finite-length category, with values in smooth representations. -/
def Matches.finiteRankIso (t : ℕ) :
    (R.finiteRank.{u,v} t).ι ⋙ (SmoothRep.finiteLengthProperty G).ι ⋙
        C.terminal (Fintype.card R.chart.Roots - t) ≅
      (R.finiteRank.{u,v} t).ι ⋙ R.aubertAction ⋙ (SmoothRep.finiteLengthProperty G).ι :=
  Functor.isoWhiskerLeft ((R.rankProperty.{u,v} t).lift
    ((R.finiteRank.{u,v} t).ι ⋙ (SmoothRep.finiteLengthProperty G).ι) (fun A => A.property))
    (m.rankIso t)

end CoTempered.RationalRealization
end Langlands.Endoscopy
