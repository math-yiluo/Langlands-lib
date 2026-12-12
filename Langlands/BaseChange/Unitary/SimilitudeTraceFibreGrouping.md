# Grouping rational trace terms

`similitudeTracePairIdentity_of_fibreValues` compares the two finite
geometric expansions from `SimilitudeGlobalTraceInputs`. The ordinary terms
have regular rational parameters. Rational norm descent assigns one to each
twisted term. The proof takes the quotient of regular rational parameters by
simultaneous local stable conjugacy on the norm-one group. Reflection of
stable conjugacy through the Weil diagonal identifies both fibre predicates
with equality of parameters in this quotient. The union of the two finite
images indexes the two regrouped sums.

On each fibre the geometric comparison identifies the two subtotals with the
weighted orbital sums. The hypothesis on the prescribed factorization
compares the value on a nonempty twisted fibre with the ordinary value
divided by \(l\). The empty fibre clause gives the same equality when the
upper fibre is empty. The ratio of the two weighted expressions is then
\((l\gcd(2,n,l))^{-1}\), which gives the comparison after summing over the
finite parameter set.

This implements the grouping of the regular elliptic terms in Clozel,
*The fundamental lemma for stable base change*, Duke Math. J. **61** (1990),
p. 291, (6.20) and (6.22), with the coefficient from the formal similitude
geometric comparison.
