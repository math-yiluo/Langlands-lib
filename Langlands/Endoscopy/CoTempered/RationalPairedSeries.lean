import Langlands.Endoscopy.CoTempered.RationalConcentration
import Langlands.Endoscopy.CoTempered.RationalInducedSupport
import Langlands.Representation.Aubert.General.RationalJacquetRank

/-! # The terminal degree shift for standard induction -/

noncomputable section
open CategoryTheory
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
universe u v

namespace Langlands.Aubert.General

/-- The inducing representation is a quotient of the normalized Jacquet
module of its induction, by descended evaluation at the identity. -/
theorem quotient_jacquet_induction {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {P M U : Subgroup G}
    (d : IsSemidirectDecomposition P M U) (hu : IsClosed (U : Set G))
    (hc : Continuous d.projection) (hδ : IsUnimodularModulus U hu)
    (A : SmoothRep.{0,u,max u v} ℂ M) :
    SmoothRep.IsQuotient A ((jacquetFunctor d hu).obj ((normalizedInductionFunctor d hu).obj A)) := by
  let X := (normalizedInductionFunctor d hu).obj A
  let f := FirstAdjointness.equiv d hu hδ X A (SmoothRep.hom (𝟙 X))
  refine ⟨SmoothRep.ofHom f, fun x => ?_⟩
  obtain ⟨y,hy⟩ := normalizedInduction_eval_surjective d hu hc A x
  exact ⟨Jacquet.Localization.mk X.representation U 1 y, hy⟩

end Langlands.Aubert.General

namespace Langlands.Endoscopy
open scoped CategoryTheory.MonObj
open GroupScheme Langlands.Endoscopy.Classification Aubert.General Aubert.General.RationalPointFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

namespace Classification.LocalGroup.RationalChart

theorem InSeries.ofIso {R : RationalChart F} {I : Finset R.Roots}
    {A B : SmoothRep.{0,u,max (u+1) v} ℂ R.X} (h : R.InSeries I A) (f : B ≅ A) :
    R.InSeries I B :=
  ⟨SmoothRep.hasFiniteLength_of_iso f.symm h.length, IsInSupportCategory.of_iso h.support f⟩

end Classification.LocalGroup.RationalChart

namespace CoTempered.RationalRealization.OppositeParabolicData
variable {G : Type u} [Group G] [TopologicalSpace G]
    {E : RationalRealization F G} (P : E.OppositeParabolicData)
    {Z : Type u} [Group Z] [TopologicalSpace Z] (e : P.M ≃ₜ* Z)

/-- The standard Levi has one simple root for each retained simple root. -/
def retainedEquiv : P.leviChart.Roots ≃ P.K :=
  letI := (aubertLeviScheme_isConnectedReductive E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic P.K).isAffineHom
  leviSimpleRootEquivOfEq E.chart.i P.leviChart.i E.chart.ν P.K
    (leviChart_simple E.chart.reductive E.chart.i E.chart.ν E.chart.maximal E.chart.generic P.K)

theorem levi_card : Fintype.card P.leviChart.Roots = P.K.card :=
  (Fintype.card_congr P.retainedEquiv).trans (Fintype.card_coe P.K)

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- Support indices on the ambient group and the standard Levi of the
same cardinality, in the chosen coordinates on both groups. -/
structure PairedSeries (A : SmoothRep.{0,u,max (u+1) v} ℂ Z) where
  ambient : Finset E.chart.Roots
  coeff : Finset P.leviChart.Roots
  length : A.HasFiniteLength
  induced : E.chart.InSeries ambient (E.rep (P.inductionFunctor.obj (SmoothRep.pullback e A)))
  inducing : P.leviChart.InSeries coeff ((P.realizeLevi e).rep A)
  card : coeff.card = ambient.card

variable {P e} {A : SmoothRep.{0,u,max (u+1) v} ℂ Z}

theorem PairedSeries.rank (S : P.PairedSeries e A) :
    P.inductionRank e S.ambient.card A :=
  ⟨S.length, rank_of_rationalAubertSupport.{u,v} E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic _ S.induced.support⟩

theorem PairedSeries.shift (S : P.PairedSeries e A) :
    Fintype.card E.chart.Roots - S.ambient.card =
      (Fintype.card E.chart.Roots - P.K.card) +
        (Fintype.card P.leviChart.Roots - S.coeff.card) := by
  have h := Finset.card_le_univ S.coeff
  have k := Finset.card_le_univ P.K
  have := S.card
  rw [P.levi_card] at h ⊢
  omega

variable (P e)

/-- Start with a support of the whole induction and use Jacquet restriction
to obtain a support of exactly the same rank on its irreducible coefficient. -/
def pairedSeries (A : SmoothRep.{0,u,max (u+1) v} ℂ Z) (ha : A.IsIrreducible) :
    P.PairedSeries e A := by
  let B := SmoothRep.pullback e A
  let W := SmoothRep.pullback P.leviEquiv B
  have hb : B.IsIrreducible := (SmoothRep.isIrreducible_pullbackFunctor_obj_iff e A).mpr ha
  have hw : W.IsIrreducible :=
    (SmoothRep.isIrreducible_pullbackFunctor_obj_iff P.leviEquiv B).mpr hb
  let X := (canonicalStandardInductionFunctor.{u,max (u+1) v} E.chart.reductive E.chart.i
    E.chart.ν E.chart.maximal E.chart.generic P.K).obj W
  let I := standardInductionSupport.{u,v} E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic P.K W hw
  have hl : X.HasFiniteLength := canonicalStandardInduction_preservesFiniteLength.{u,max (u+1) v}
    E.chart.reductive E.chart.i E.chart.ν E.chart.maximal E.chart.generic P.K W
    (SmoothRep.hasFiniteLength_of_isIrreducible hw)
  have c : P.inductionFunctor.{u,v}.obj B ≅ SmoothRep.pullback E.equiv.symm X :=
    P.inductionFunctor.mapIso ((SmoothRep.pullbackEquivalence P.leviEquiv).unitIso.app B) ≪≫
      (P.inductionChartIso.{u,v}.app W).symm
  have f : E.rep (P.inductionFunctor.{u,v}.obj B) ≅ X :=
    (SmoothRep.pullbackFunctor E.equiv).mapIso c ≪≫
      (SmoothRep.pullbackEquivalence E.equiv).counitIso.app X
  have hX : E.chart.InSeries I.val X := ⟨hl,I.property.1⟩
  have hr := (rationalStandardJacquet_rank.{u,v} E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic P.K I.val.card X I.property.2 hl).2
  let closedU := canonicalStandardUnipotent_isClosed E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic
  have hq := quotient_jacquet_induction.{u,max (u+1) v}
    (isSemidirectDecomposition_of_standardCocharacterStatement E.chart.i E.chart.ν
      standardCocharacter E.chart.reductive E.chart.maximal E.chart.generic P.K) (closedU P.K)
    (continuous_standard_projection E.chart.i E.chart.ν standardCocharacter E.chart.reductive
      E.chart.maximal E.chart.generic P.K)
    (standardUnipotent_isUnimodular E.chart.i E.chart.ν closedU
      (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
        E.chart.i E.chart.ν standardCocharacter E.chart.reductive E.chart.maximal E.chart.generic)
      P.K) W
  letI : TopologicalSpace (Standard.leviScheme E.chart.i E.chart.ν
    (rootSet E.chart.i E.chart.ν P.K)).rationalPoints := P.leviChart.top
  let l := leviRationalPointHomeomorph E.chart.i E.chart.ν P.K
  have hj := (SmoothRep.isIrreducible_pullbackFunctor_obj_iff l W).mpr hw
  apply Classical.choice
  obtain ⟨J,hc,hJ⟩ := hr _ hj (hq.isSubquotient.pullback l)
  exact ⟨⟨I.val,J,SmoothRep.hasFiniteLength_of_isIrreducible ha,hX.ofIso f,
    ⟨SmoothRep.hasFiniteLength_of_isIrreducible hj,
      rationalAubertSeries_support P.leviChart.reductive P.leviChart.i P.leviChart.ν
        P.leviChart.maximal P.leviChart.generic J hJ⟩,hc⟩⟩

end CoTempered.RationalRealization.OppositeParabolicData
end Langlands.Endoscopy
