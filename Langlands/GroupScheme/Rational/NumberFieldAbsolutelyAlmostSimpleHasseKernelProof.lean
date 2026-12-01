import Langlands.GroupScheme.Rational.NumberFieldHasseKernelTypeReduction
import Langlands.Algebra.NumberFieldReducedNormLocalityProof
import Langlands.GroupScheme.Rational.NumberFieldOuterTypeAHasseProof
import Langlands.GroupScheme.Rational.NumberFieldTypeBHasseProof
import Langlands.GroupScheme.Rational.NumberFieldQuaternionicSpinHasse
import Langlands.GroupScheme.Rational.NumberFieldTrialitarianHasseProof
import Langlands.GroupScheme.Rational.NumberFieldTypeE6HasseReduction
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE6VanishingProof
import Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticHasseProof
import Langlands.GroupScheme.Rational.NumberFieldTypeE7HasseProof
import Langlands.GroupScheme.Rational.NumberFieldTypeE8HasseProof
import Langlands.GroupScheme.Rational.NumberFieldTypeF4HasseProof

/-! # The number-field Hasse kernel for absolutely almost-simple simply connected groups

The Hasse principle for simply connected groups over a number field `F` (Platonov–Rapinchuk,
*Algebraic Groups and Number Theory* (1994), §6.1, printed pp. 285–286) says that
`H¹(F, G) → ∏_v H¹(F_v, G)` is injective; Theorem 6.6 there (printed p. 286) gives the
bijectivity onto the product over the archimedean places, and §§6.7–6.8 present the
arguments for the classical and the exceptional types. This module proves the trivial kernel
of this map for absolutely almost-simple `G` and cocycles on finite Galois field covers, by
applying the type-by-type reduction
`numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel_of_types` to the type-wise
kernels proved in the Library.

In type `E₇` the printed argument (§6.8, printed p. 386) applies Theorem 6.6 to a subgroup
of type `A₇` that is not simply connected. Over the quadratic splitting field `L` it becomes
isomorphic to `SL₈/μ₂`, because the `A₇` coroot lattice has index two in the cocharacter
lattice of its maximal torus; over the base field it is a nonsplit form, since the generator
of `Gal(L/F)` acts as `−1` on the characters of that torus
(`notes/errata/platonov-rapinchuk-1994-e7-a7-subgroup.md`). The Library's type `E₇` kernel
`numberFieldTypeE7Hasse` does not use that subgroup: its quadratic step is the anisotropic
quadratic toral kernel `numberFieldQuadraticAnisotropicToralKernel`, proved through rank-one
coroot subgroups. -/

universe u

namespace Langlands.GroupScheme

/-- Hasse principle (Platonov–Rapinchuk 1994, §6.1, printed pp. 285–286): for a simply connected
absolutely almost-simple group over a number field, a cocycle on a finite Galois field cover
is trivial if its pullback to the full cover is trivial at every place. -/
theorem numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel :
    NumberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernelStatement.{u} :=
  numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel_of_types
    Langlands.CentralSimple.numberFieldReducedNormLocality
    numberFieldOuterTypeAHasse
    numberFieldTypeBSimplyConnectedGaloisHasseKernel
    numberFieldQuaternionicSpinHasse
    numberFieldTrialitarianTypeDHasse
    (numberFieldTypeE6Hasse_of_totallyComplex_quadratic
      numberFieldTotallyComplexTypeE6Vanishing numberFieldTypeE6QuadraticHasse)
    numberFieldTypeE7Hasse
    numberFieldTypeE8Hasse
    numberFieldTypeF4Hasse

end Langlands.GroupScheme
