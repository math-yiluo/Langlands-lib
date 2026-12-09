# Continuation from a finite family of holomorphic profiles

`profileAdjugateCoordinates` applies the adjugate of a profile evaluation matrix
to the input function's values at the selected evaluation points. On any
linear combination of the profiles this returns the coefficient vector
multiplied by the determinant.

`exists_holomorphic_smul_of_finite_profiles` considers a family with meromorphic
scalar tests and a finite collection of holomorphic profiles on a connected
open set. The tests are continuous linear functionals that separate values.
If the scalar test function lies in the span of the tested profiles on a
nonempty open patch of regular parameters, a nonzero holomorphic factor makes
the whole family holomorphic on the regular part of the profile domain.

The proof uses the evaluation matrices of `HolomorphicFiniteRank`. It selects a
profile subfamily of maximal rank at some parameter and an evaluation minor
that witnesses this rank. Wherever the minor is nonzero, the chosen profiles
span all tested profiles. Applying the adjugate then reconstructs the family
multiplied by the determinant on the initial patch. The reconstructed family
is holomorphic at every regular parameter. The scalar identities extend
using `ContinuationUniqueness.eq_of_hasLocalDenominators`, and separation
gives equality of the vector-valued families.
