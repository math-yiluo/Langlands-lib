import Langlands.GroupScheme.Rational.TypeE8QuinticTwistCasesReduction
import Langlands.GroupScheme.Rational.SolvableTwoThreeTypeAFourVanishing
import Langlands.GroupScheme.Rational.TypeE8QuinticNoSmallExtension

/-!
# Reduction of the quintic case of type `E_8` to the quadratic and cubic cases and isotropic twists

Over a totally complex number field, the triviality of cocycles of quasi-split simply
connected groups of type `E_8` on Galois covers of degree `5` follows from the cases of
degree `2` and `3` and from the vanishing of cocycles whose twist is isotropic: statement
`NumberFieldTotallyComplexTypeE8QuinticIsotropicReductionStatement`, proved by
`numberFieldTotallyComplexTypeE8Quintic_of_isotropicTwistVanishing`. The anisotropic twists
are treated over the solvable `{2,3}`-compositum of the number field, a field without
extensions of degree `2`, `3` or `4`, by
`typeE8QuinticAnisotropicTwistVanishing_of_hasNoExtensionOfDegreeAtMostFour`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IntermediateField
open Langlands.FieldTheory

namespace Langlands.GroupScheme

/-- Over a field `F` of characteristic zero without extensions of degree `2`, `3` or `4`
over which simply connected groups of type `A_4` have trivial cocycles, a cocycle of a
quasi-split simply connected group of type `E_8` on a Galois cover of degree `5` is trivial
whenever its twist is anisotropic: the twist has a maximal torus which is anisotropic and
split by the cover, and the cocycles of such a torus vanish in the twist. -/
theorem typeE8QuinticAnisotropicTwistVanishing_of_hasNoExtensionOfDegreeAtMostFour
    (F : Type u) [Field F] [CharZero F] (hF : HasNoExtensionOfDegreeAtMostFour F)
    (hA : TypeAFourCocycleVanishing F) : TypeE8QuinticAnisotropicTwistVanishing F := by
  intro G _ _ d e hsc habs hCartan hqs L _ _ _ _ hdeg ξ H φ hAff hE han
  obtain ⟨T, j, hj, hTa, hTs⟩ :=
    typeE8QuinticAnisotropicTwistTorus_of_hasNoExtensionOfDegreeAtMostFour F hF G d e hsc habs
      hCartan hqs L hdeg ξ H φ hAff hE han
  exact typeE8QuinticTwistTorusVanishing F hA G d e hsc habs hCartan hqs L hdeg ξ H φ hAff hE
    T j hj hTa hTs

/-- The solvable `{2,3}`-compositum of a field of characteristic zero has no extensions of
degree `2`, `3` or `4`. -/
theorem hasNoExtensionOfDegreeAtMostFour_solvableTwoThreeClosure
    (K : Type u) [Field K] [CharZero K] :
    HasNoExtensionOfDegreeAtMostFour
      (solvableTwoThreeClosure : IntermediateField K (SeparableClosure K)) :=
  fun E _ _ _ hle =>
    solvableTwoThreeClosure_finrank_eq_one_of_le_four K (SeparableClosure K) E hle

/-- Over the solvable `{2,3}`-compositum of a totally complex number field, a cocycle of a
quasi-split simply connected group of type `E_8` on a Galois cover of degree `5` is trivial
whenever its twist is anisotropic. -/
theorem typeE8QuinticAnisotropicTwistVanishing_solvableTwoThreeClosure
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K] :
    TypeE8QuinticAnisotropicTwistVanishing
      (solvableTwoThreeClosure : IntermediateField K (SeparableClosure K)) :=
  typeE8QuinticAnisotropicTwistVanishing_of_hasNoExtensionOfDegreeAtMostFour _
    (hasNoExtensionOfDegreeAtMostFour_solvableTwoThreeClosure K)
    (typeAFourCocycleVanishing_solvableTwoThreeClosure K)

/-- The quintic case of type `E_8` over totally complex number fields follows from the
quadratic and cubic cases and from the vanishing, over totally complex number fields, of the
cocycles of quasi-split simply connected groups of type `E_8` whose twist contains a closed
copy of `𝔾_m`. -/
def NumberFieldTotallyComplexTypeE8QuinticIsotropicReductionStatement : Prop :=
  NumberFieldTotallyComplexTypeE8QuadraticCubicStatement.{u} →
    NumberFieldTotallyComplexTypeE8IsotropicTwistVanishingStatement.{u} →
    NumberFieldTotallyComplexTypeE8QuinticStatement.{u}

/-- Proof of `NumberFieldTotallyComplexTypeE8QuinticIsotropicReductionStatement`: by the
quadratic and cubic cases it suffices to trivialize the scalar extension of a quintic cocycle
to the solvable `{2,3}`-compositum; there the twist is either anisotropic, a case which holds
over the compositum, or isotropic, a case which descends to a number field. -/
theorem numberFieldTotallyComplexTypeE8Quintic_of_isotropicTwistVanishing :
    NumberFieldTotallyComplexTypeE8QuinticIsotropicReductionStatement.{u} :=
  fun h23 hiso => numberFieldTotallyComplexTypeE8Quintic_of_solvableTwoThreeBaseChange h23
    (typeE8QuinticVanishingAfterSolvableTwoThreeBaseChange_of_twistCases hiso
      fun K _ _ _ => typeE8QuinticAnisotropicTwistVanishing_solvableTwoThreeClosure K)

end Langlands.GroupScheme
