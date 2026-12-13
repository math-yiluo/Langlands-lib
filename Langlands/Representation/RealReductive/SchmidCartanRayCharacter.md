# The split numerator from ray character formulas

`HasRayCharacterFormula` is a local identity on a positive ray. The
character multiplied by a given denominator agrees with a prescribed
numerator for small wall coordinates and small positive normal parameter.

`schmidSplitCartanExpansion_eq_numerator_of_rayCharacter` concerns a smooth
regular class representative of a Casimir eigendistribution at a rank-one
wall. It assumes the reflected weight data and the two local ray formulas,
using smooth denominators $A,B$ whose squares are constant nonzero multiples
of the respective discriminants. The split denominator vanishes along the
wall and has a simple zero at the origin. On the split side the formula
also holds eventually at positive infinity for each wall point near zero.
The character satisfies the regular discriminant-weighted bound by a power
of one plus Cartan length.

The theorem gives the split exponential sum as Schmid's signed numerator
times $u A'(0)/B'(0)$, where primes are normal derivatives and $u$ is the
nonzero compact normal scale. In the compact formula the prefactor $u$
cancels the reciprocal in `schmidCartanRaySum`, so the input coefficients
on the Weyl subset are the given signs.

The proof uses the common multiplier $M$ of `RealCartanRankOneRayDenominator`.
Multiplying the two character identities by $M(z,\pm t^2)/A'(0)$ gives the
ray numerators for `SchmidCartanGroupMatching`, with the relative factor
absorbed into the compact signs. These multipliers have zero normal derivative
at the wall and equal nonzero wall values near the origin.

For growth, the coroot lies in the symmetric part of the Lie algebra.
Cartan length is homogeneous on its positive ray. Addition in the Cartan
and the product bound for Cartan length then give $1+\ell(g(z,t))\le B_z t$
for $t\ge 1$. The square identity transfers the assumed discriminant bound
to the split numerator, with zero contribution at singular points. Taking a
natural exponent larger than the given real one gives the polynomial bound
required by the matching theorem.
