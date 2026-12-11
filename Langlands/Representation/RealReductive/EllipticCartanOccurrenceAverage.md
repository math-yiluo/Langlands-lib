# The prescribed character in a component-averaged elliptic numerator

`cartanNormalizerComponentRepresentative` chooses a normalizer representative
of each component of the zero group. These representatives exist for an
elliptic Cartan by `surjective_cartanNormalizerComponentMap`.

Suppose a continuous character of the ρ-cover has no stabilizer of imaginary
signature \(-1\). Given a local numerator with this seed on the part of the
cover over the identity component, `exists_rhoCoverCoefficient_of_component_character_average`
gives a nonzero coefficient of that seed in the averaged character. The
hypotheses supply a nonzero scalar for the local numerator, a nonzero
scalar for the component sum, and central covariance of the averaged
character. The proof uses `weylAlternant_of_component_sum` and extends
the identity to the full regular cover by central multiplication. Its scalar
contains the order of the kernel of the component-to-Weyl quotient map,
which is positive. Collecting the Weyl terms by character gives the nonzero
coefficient.

`exists_identityComponentCartanAlternant_ne_zero` also shows that the
identity-component alternant is nonzero at some regular point. If it
vanished on the regular part of the identity-component cover, the zero
function would satisfy the local identity with scalar one and could be
averaged to itself. This would give a nonzero coefficient of the zero
function, contradicting uniqueness of coefficients on the regular cover.
