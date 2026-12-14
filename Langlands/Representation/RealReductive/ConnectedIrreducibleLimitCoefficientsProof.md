# Bifinite coefficients of irreducible limits on connected groups

`connectedIrreducibleLimitCoefficients` proves that every bifinite coefficient
specified by `ConnectedIrreducibleLimitCoefficientsStatement` lies in
$L^p$ on the zero group for every real $p>2$. The group is topologically
connected. The Hilbert realization of the limit of discrete series is
irreducible. The argument allows a degenerate parameter and does not assume
that the Hilbert norm is invariant.

## From the character to a weighted integral

By `connectedLimitCharacterBound` there is a regular character representative
$\Theta$ with $\sqrt{|D|}\,|\Theta|\le B$ everywhere on the regular set.
This gives the Cartan growth hypothesis of
`exists_integrable_mul_sphericalXiWeight_of_invariantIntegralRegularity`
with exponent zero and the same constant on every Cartan. The split
character is trivial. Applying the invariant integral regularity theorem
therefore gives some $r\ge 0$ for which
$\Theta\,\Xi(1+\sigma)^{-r}$ is integrable. The orbital estimate underlying
this step is the one in Harish-Chandra, *Discrete series for semisimple Lie
groups II* (1966), Theorem 5, printed p. 32.

`weight_of_real_points` first proves this implication for groups with
connected real points. For `weight_of_dense_inner` the local tactic uses
`InnerOrbitalExtension` to replay the implication with the weaker group
hypothesis `DenseInner`. The proof uses inner type, propagation of polynomial
vanishing from a component and passage to Levi groups. The replay replaces
these three lemmas with their counterparts for `DenseInner` and constructs
proof terms checked by the kernel. A connected group has inner type and its
identity component is the whole group, so `InnerOrbital.of_connected`
applies. Taking norms and using positivity of the weight then gives the
finite nonnegative integral required by the smoothed trace estimate.

## From the weighted integral to coefficients

The compact Cartan in the limit datum makes the zero group the full group
and the split Lie component trivial. The limit construction gives
admissibility. With these facts, `bifinite_bound_of_weighted_character`
bounds the given coefficient by a constant times $\Xi(1+\sigma)^r$.
The shell estimate `polynomialXi_memLp` and continuity of the coefficient
finish the proof by domination.

For the character argument and the coefficient criterion see Knapp,
*Representation Theory of Semisimple Groups* (1986), Theorem 12.26(a),
printed pp. 460–462, Theorem 12.23, p. 456, and Theorem 8.53(a), p. 260.
The weighted integral here comes directly from the character numerator
and the orbital estimates, without a prior temperedness hypothesis.
