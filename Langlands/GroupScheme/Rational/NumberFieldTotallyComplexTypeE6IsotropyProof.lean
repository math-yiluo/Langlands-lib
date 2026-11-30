import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE6VanishingProof

/-! # Isotropy of simply connected E₆ over totally complex number fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.GroupScheme

open Langlands.CentralSimple

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

private local instance finiteTypeBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹LocallyOfFiniteType G.X.hom›

/-- Every affine locally finite-type simply connected absolutely almost-simple group of
type E₆ over a totally complex number field has positive split rank. -/
theorem numberFieldTotallyComplexTypeE6Isotropy :
    NumberFieldTotallyComplexTypeE6IsotropyStatement.{u} := by
  have hEmbedding : NumberFieldUnitaryEmbeddingStatement.{u} :=
    numberFieldUnitaryEmbeddingReduction numberFieldLandherr numberFieldLocalGlobalEmbedding
      (maximalSubfieldConjugacy_of_etaleOverField maximalEtaleConjugacyOverField)
      numberFieldUnitaryEmbeddingClass
  have hNormTorus : NumberFieldUnitaryNormTorusStatement.{u} :=
    numberFieldUnitaryNormTorusReduction numberFieldUnitaryAlmostAllEmbedding
      numberFieldUnitaryRegularLocal numberFieldUnitaryLocalRootNeighborhood
      Langlands.Global.conjugateReciprocalIrreduciblePlace
  have hNorm := numberFieldUnitaryNormReduction hEmbedding hNormTorus
  have hOuter := numberFieldOuterTypeAHasse_of_unitaryPresentation
    outerTypeAUnitaryAlgebraPresentation numberFieldLandherr hNorm
  have hTrial := numberFieldTotallyComplexTrialitarianTypeD4Isotropy_of_quadraticQuasiSplit
    (numberFieldTrialitarianQuadraticQuasiSplit_of_totallyComplexVanishing
      totallyComplexQuasiSplitTrialitarianCocycleVanishing)
  have hInner : NumberFieldTotallyComplexInnerTypeE6IsotropyStatement.{u} :=
    numberFieldTotallyComplexInnerTypeE6IsotropyReduction hTrial
      numberFieldTorusCocycleCyclotomicSplitting hOuter
  intro F _ _ hF G _ _ d e hsc habs hE
  by_cases hstar : d.StarIsTrivial
  · exact hInner F hF G d e hsc habs hE hstar
  · apply numberFieldTotallyComplexOuterTypeE6IsotropyReduction F hF G d e hsc hE hstar
    let K := d.starField
    obtain ⟨hquad, _, p, f, hcart, hInnerK⟩ := typeE6OuterQuadraticStarField F G d e hE hstar
    let : Algebra.IsQuadraticExtension F K := hquad
    have hdeg : Module.finrank F K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F K
    let : FiniteDimensional F K := .of_finrank_pos (by rw [hdeg]; decide)
    let : NumberField K := NumberField.of_module_finite F K
    let : IsTotallyComplex F := hF
    let : Algebra K (SeparableClosure K) := (separableClosure K (AlgebraicClosure K)).algebra
    let GK := (GroupScheme.baseChange (algebraBaseMap F K)).obj G
    exact hInner K (isTotallyComplex_of_algebra F K) GK p f
      (isSimplyConnectedFieldExtension F K G hsc) habs.baseChange_of_algebraicExtension hcart
      hInnerK

end Langlands.GroupScheme
