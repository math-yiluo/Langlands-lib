# Proof of the discrete series holomorphy reduction

`discreteSeriesHolomorphyReduction` proves
`DiscreteSeriesHolomorphyReductionStatement` by applying the same argument to the
real and complex parameter systems. In both systems a discrete series parameter
has real exponent zero. Its singleton parameter list thus witnesses
`IsTemperedBlock`. The two systems also supply differentiability of their
epsilon factors for normalized composition.

`discreteSeries_holomorphicAt_of_inversions` proves holomorphy with
\(\operatorname{Re}(s_i-s_j)>-1\) on the inversions of \(\sigma\). The identity
case uses `normalizedHolomorphicAt_one`. For a nonidentity \(\sigma\), choose an
adjacent descent and let \(\tau\) exchange those indices. The adjacent
holomorphy premise treats negative real differences and tempered holomorphy
treats nonnegative real differences. The inversion count drops by one in
\(\sigma\tau\), and `permutationInversions_mul_of_length_additive` sends its
inversions back to inversions of \(\sigma\) via \(\tau^{-1}\). The induction
hypothesis applies with the permuted blocks and exponents. A normalized
presentation of the product is obtained from tempered holomorphy at
\(s_i=-i\). `normalizedHolomorphicAt_mul` and
\((\sigma\tau)\tau=\sigma\) give the desired holomorphy.

For nonvanishing, choose \(\rho\) so that \(t=\rho s\) has decreasing real
parts. The inversion-strip lemma gives holomorphy of the sorting arrow at \(s\)
and of the sorting arrow after undoing the permutation. Tempered holomorphy at
\(t\) gives holomorphy of the undoing arrow. Applying
`bijective_comp_of_mul_eq_one` to the two consecutive composites makes each
composite bijective. It follows that the value of the undoing arrow is
injective, and that the value \(C\) of the sorting arrow is both injective and
surjective.

At \(t\), `TemperedHolomorphyStatement` gives a nonzero value \(D\) for
\(\sigma\rho^{-1}\). Since \((\sigma\rho^{-1})\rho=\sigma\),
`normalizedValue_comp` identifies every value for \(\sigma\) at \(s\) with
\(D\circ C\). Surjectivity of \(C\) implies \(D\circ C\ne 0\).
