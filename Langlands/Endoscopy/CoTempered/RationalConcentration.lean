import Langlands.Endoscopy.CoTempered.TerminalConcentration
import Langlands.Representation.Aubert.General.CanonicalRationalCorrectedTheorem36Proof
import Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof
import Langlands.Representation.Aubert.General.RationalInductionRank
import Langlands.Representation.Aubert.General.RationalSharpClassFormulaInputs
import Langlands.Representation.Aubert.General.RationalSupportCategoryJacquetVanishingProof

/-! # Concentration on a rational cuspidal support category -/

noncomputable section
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
universe u v

namespace Langlands.Endoscopy
open scoped CategoryTheory.MonObj
open GroupScheme Langlands.Endoscopy.Classification Aubert.General Aubert.General.RationalPointFamily
  Aubert.Twisted

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

namespace Classification.LocalGroup.RationalChart
variable (R : RationalChart F)

/-- Finite length and membership of one rational support category, recorded
on the smooth object in the rational chart. -/
structure InSeries (I : Finset R.Roots) (A : SmoothRep.{0,u,max (u+1) v} ℂ R.X) : Prop where
  length : A.HasFiniteLength
  support : rationalAubertSupport R.reductive R.i R.ν R.maximal R.generic I A

/-- Choose a support index for an irreducible object. -/
def seriesOfIrreducible (A : SmoothRep.{0,u,max (u+1) v} ℂ R.X) (ha : A.IsIrreducible) :
    {I : Finset R.Roots // R.InSeries I A} := by
  apply Classical.choice
  obtain ⟨I,h⟩ := rationalAubertSeries_exists.{u,v} R.reductive R.i R.ν R.maximal R.generic A ha
  exact ⟨⟨I, SmoothRep.hasFiniteLength_of_isIrreducible ha,
    rationalAubertSeries_support R.reductive R.i R.ν R.maximal R.generic I h⟩⟩

theorem concentrated (I : Finset R.Roots) (A : SmoothRep.{0,u,max (u+1) v} ℂ R.X)
    (h : R.InSeries I A) :
    R.removed.Concentrated.{u,max (u+1) v} A (Fintype.card R.Roots - I.card) := by
  let decP := isSemidirectDecomposition_of_standardCocharacterStatement R.i R.ν
    standardCocharacter R.reductive R.maximal R.generic
  let closedU := canonicalStandardUnipotent_isClosed R.reductive R.i R.ν R.maximal R.generic
  constructor
  · intro k
    have hl := SharpClassFormula.degree_hasFiniteLength.{u,u,max (u+1) v}
      (parabolic R.i R.ν) (levi R.i R.ν) (unipotent R.i R.ν) decP closedU
      (canonicalStandardParabolicFiniteLength.{u,v} R.reductive R.i R.ν R.maximal R.generic
        dynamicInductionFiniteLength dynamicJacquetFiniteLength) A h.length k
    exact rationalPointsFiniteLengthAdmissible.{u,max (u+1) v} F R.G R.reductive _ hl
  · exact canonicalRationalCorrectedTheorem36.{u,v} F R.G R.reductive R.T R.i R.maximal
      R.ν R.generic I A h.support
  · intro s hs
    let K : Finset R.Roots := Finset.univ \ s
    have hK : K.card < I.card := by
      dsimp [K]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ]
      have := Finset.card_le_univ s
      omega
    let hn := canonicalPointNormalizerComparison R.reductive R.i R.maximal
    let hz := canonicalPointCentralizerComparison R.reductive R.i R.maximal
    have hv := rationalSupportCategoryJacquetVanishing.{u,v} F R.G R.reductive R.T R.i
      R.maximal R.ν R.generic standardCocharacter standardLeviIntersection
      (relativeRootSystem F R.G R.reductive R.T R.i R.maximal) hn hz closedU
      (canonicalStandardLevi_isClosed R.i R.ν)
    let _ : Subsingleton (Jacquet.Localization.Coinvariants A.representation (R.removed.U s) 1) :=
      jacquet_subsingleton_of_card_lt (fun _ _ _ a => rootAssociation_card_eq R.i R.ν hn hz a)
        hv hK A h.support
    unfold Aubert.General.Complex.Term
    infer_instance

end Classification.LocalGroup.RationalChart

namespace CoTempered.RationalRealization

variable {G : Type u} [Group G] [TopologicalSpace G] {K : Subgroup G}
    [LocallyCompactSpace K] [NonarchimedeanGroup K] {D : IndexTwo K}
    {E : RationalRealization F K} {C : D.TerminalData E.chart.Roots}

/-- The Euler hypotheses follow from finite length and uniform rational
support after restriction to the identity component. -/
theorem Matches.exactTerminal (m : E.Matches C.family)
    (A : SmoothRep.{0,u,max (u+1) v} ℂ G) (I : Finset E.chart.Roots)
    (h : E.chart.InSeries I (E.rep (SmoothRep.restrictSubgroup K A))) :
    ComponentEuler.ExactTerminal.{u,max (u+1) v,u} C A (Fintype.card E.chart.Roots - I.card) :=
  ComponentEuler.exactTerminal_of_chart.{u,max (u+1) v} C m.familyChart A
    (E.chart.concentrated I _ h)

end CoTempered.RationalRealization
end Langlands.Endoscopy
