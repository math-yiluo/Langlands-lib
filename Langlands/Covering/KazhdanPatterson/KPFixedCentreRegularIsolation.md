# Spherical isolation from regular tests with fixed centre

Flicker–Kazhdan, *Metaplectic correspondence* (1986), §15, use strictly decreasing integral weights whose last entry is zero. In §§19–20, pp. 84–86, they use character independence at an auxiliary unramified place to remove that place from the comparison. This module proves an algebraic form of the isolation step, allowing arbitrary repetition of the finitely many relevant exponents. The regular trace formulas, Weyl support and the required finiteness are inputs.

## Normalized weights

`HasKPRegularExponentSupport` requires that the supports of a family of complex coefficient functions on the characters of the weight lattice lie in a single finite set. Every character in that set must have the same values on constant weights. The coefficients can already include the traces at all other places.

To test vanishing of one such expansion, subtract the last coordinate from every coordinate of a strictly decreasing weight. The resulting weight is still strictly decreasing. The original evaluation is the new evaluation times the common scalar character evaluated at the subtracted constant. Thus vanishing on the normalized weights implies vanishing on all strict weights. The linear independence theorem in `BaseChange.StrictWeightCharacters` gives zero coefficients.

In `HasKPRegularExponentSupport.hasSum_coefficient`, `none` is the source and `some i` denotes a spectral term. Restrict the coefficient space to the finite set of possible characters. The normalized evaluations separate this finite-dimensional space, so they span its dual. Induction on the span transports each `HasSum` identity to every coordinate functional. In particular the individual coefficient sums converge. No exchange of two infinite sums is required.

## The spherical parameter

`hasSum_kpRegular_spherical` cancels a common nonzero factor in the regular test formula. For a character that occurs with a specified positive multiplicity on exactly the spherical terms of a chosen label, it then divides the coefficient identity by that multiplicity.

For `hasSum_kpRegular_sourceSpectrum`, let $b_i$ be the inducing tuples, $l_i$ positive pullback degrees, and $a_i$ the remaining trace weights. The input `HasWeylJacquetSupport` bounds each exponent multiset by the Weyl multiset of $b_i$, gives the whole multiset on spherical terms, and excludes opposite order on the other terms. Assume the tuples $b_i^{l_i}$ with $a_i\ne 0$ form a finite set and have a common coordinate product. Their permutations form a finite set with the same product, giving `HasKPRegularExponentSupport` after multiplication by $a_i$.

The opposite weight character of `BaseChange.WeylSphericalTraceReplacement` detects each powered spherical parameter, with the corresponding nonzero multiplicity. Applying this at the parameter of the spherical source shows that the sum of the $a_i$ over spherical terms with that same powered parameter equals the source weight. This does not assert that a particular automorphic spectrum satisfies the hypotheses.
