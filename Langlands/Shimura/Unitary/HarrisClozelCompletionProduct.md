# Products of local spherical tests

`completionProduct` forms a rational linear Hecke element from a spherical Hecke element at each completion over a rational prime. Under `completionCosets` its values are the products of the given values. The support is the product of their finite supports, and the equivariance of the projections gives left invariance under the linear level.

`completionProduct_sum` evaluates the sum against any product of local functions. Since a product of rational numbers is nonzero precisely when every factor is nonzero, the coset equivalence restricts to a bijection of the supports. The finite product of sums then expands into the required sum.

`completionProduct_act` applies this identity to the local spherical sections. Given a spherical base-change homomorphism at an unramified prime and a subquotient of the unitary principal series of an unramified character, the transferred element acts on the unitary level vectors by the product of the local sums at the normalized position values. This is derived from `unitaryBaseChange_act` by expanding the norm character with `unitaryNormCharacter_sectionWeights` and applying `completion_section_eq_weight` to each factor.
