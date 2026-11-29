import Langlands.Algebra.CentralSimple.NumberFieldLandherr
import Langlands.GroupScheme.Rational.NumberFieldInnerTypeE6IsotropyReduction
import Langlands.GroupScheme.Rational.NumberFieldOuterTypeAHasseReduction
import Langlands.GroupScheme.Rational.NumberFieldTypeE6BranchLeviReduction
import Langlands.GroupScheme.Rational.NumberFieldTypeE6OuterIsotropyReduction
import Langlands.GroupScheme.Rational.QuasiSplitSplittingReduction
import Langlands.GroupScheme.SimplyConnected.OuterTypeAUnitaryAlgebraPresentationProof

/-! # Assembling totally complex E₆ vanishing -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

private local instance finiteTypeBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹LocallyOfFiniteType G.X.hom›

private theorem e6Isotropy_of_innerIsotropy
    (hInner : NumberFieldTotallyComplexInnerTypeE6IsotropyStatement.{u}) :
    NumberFieldTotallyComplexTypeE6IsotropyStatement.{u} := by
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
      (isSimplyConnectedFieldExtension F K G hsc) habs.baseChange_of_algebraicExtension hcart hInnerK

/-- Inner E₆ isotropy and the outer type A Hasse kernel give totally complex E₆
vanishing on the supplied finite Galois cover. -/
theorem numberFieldTotallyComplexTypeE6Vanishing_of_innerIsotropy
    (hInner : NumberFieldTotallyComplexInnerTypeE6IsotropyStatement.{u})
    (hOuter : NumberFieldOuterTypeAHasseStatement.{u}) :
    NumberFieldTotallyComplexTypeE6VanishingStatement.{u} :=
  numberFieldTotallyComplexTypeE6Vanishing_of_branchDistinguished
    (numberFieldTotallyComplexTypeE6BranchDistinguished_of_isotropy
      (e6Isotropy_of_innerIsotropy hInner)) hOuter

/-- The unitary norm theorem supplies the remaining type A input through the
unitary algebra presentation and Landherr's theorem. -/
theorem numberFieldTotallyComplexTypeE6Vanishing_of_innerIsotropy_unitaryNorm
    (hInner : NumberFieldTotallyComplexInnerTypeE6IsotropyStatement.{u})
    (hNorm : Langlands.CentralSimple.NumberFieldUnitaryNormStatement.{u}) :
    NumberFieldTotallyComplexTypeE6VanishingStatement.{u} :=
  numberFieldTotallyComplexTypeE6Vanishing_of_innerIsotropy hInner
    (numberFieldOuterTypeAHasse_of_unitaryPresentation outerTypeAUnitaryAlgebraPresentation
      Langlands.CentralSimple.numberFieldLandherr hNorm)

end Langlands.GroupScheme
