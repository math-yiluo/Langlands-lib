# Unfolding the characteristic-to-regularized increment

`CharacteristicRegularizedIncrementStatement` fixes a compact that is Iwasawa
for the minimal standard parabolic, rationally covering Siegel factors using
that compact, and the lower cutoff. It chooses a common positive threshold
for the simple roots. The starting cutoff \(T\) and the displacement \(S\)
both lie in the real span of the relative coroots. Every simple root has
value at least the threshold on \(T\) and nonnegative value on \(S\).
For an integrable function on
the upper characteristic region and a regular unitary pairing expansion,
the increment of the characteristic integral minus the regularized pairing
is the sum over proper standard parabolics of the corresponding shell
differences. The first term of a shell difference is the integral of the
pulled-back function on the presented rational parabolic quotient. The
second is the sum of weighted regularized face integrals for the inner
indices contained in that parabolic.

At a common threshold for disjointness and unfolding, the actual shells
partition the upper characteristic region. The presented parabolic has
the same rational norm-one subgroup as its standard model. Its quotient
projection therefore sends the restricted Haar measure of the lift to
the restricted Haar measure of the ambient shell. The same measure identity
gives integrability of each pulled-back function.

The full-group shell is the old characteristic region because a weakly
dominant increment increases every upper weight cutoff. The proof of
weight monotonicity adds a positive multiple of the chosen regular
cocharacter and takes the limit at zero from the right. Apply
`regularizedPairingIncrement` to the regularized term and subtract the
two proper-parabolic sums term by term.

This gives the exact decomposition underlying Delorme (7.20) and (7.25).
Bounds for the individual shell differences use the comparison with
weak constant terms and the lower-Levi estimates.

P. Delorme, *On the spectral theorem of Langlands*, Advances in
Mathematics 426 (2023), 109107, §7, journal pp. 22 and 25–30.
[Published article](https://doi.org/10.1016/j.aim.2023.109107)
