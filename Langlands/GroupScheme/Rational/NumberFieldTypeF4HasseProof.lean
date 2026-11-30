import Langlands.GroupScheme.Rational.NumberFieldQuadraticToralReductionProof
import Langlands.GroupScheme.Rational.NumberFieldQuaternionicSpinHasse
import Langlands.GroupScheme.Rational.NumberFieldTrialitarianHasseProof
import Langlands.GroupScheme.Rational.NumberFieldTypeF4HasseToralReduction
import Langlands.GroupScheme.SimplyConnected.TypeF4LongRootSubgroupProof

/-! # The Hasse kernel for groups of type `F₄` over number fields -/

universe u

namespace Langlands.GroupScheme

/-- A finite Galois cover cocycle of a simply connected, absolutely almost-simple
group of type `F₄` over a number field is trivial if it is trivial at every place. -/
theorem numberFieldTypeF4Hasse : NumberFieldTypeF4HasseStatement.{u} :=
  numberFieldTypeF4Hasse_of_longRoot_quadratic
    numberFieldQuaternionicSpinHasse numberFieldTrialitarianTypeDHasse
    typeF4LongRootSubgroup numberFieldQuadraticToralReduction

end Langlands.GroupScheme
