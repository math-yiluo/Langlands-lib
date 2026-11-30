# Compact lifts for standard holomorphic Eisenstein families

`exists_compactGrowthLift_standardEisensteinFamily` assumes the
Fréchet-valued continuation in `EisensteinMeromorphicContinuationStatement`.
For a finite family of automorphic inducing forms on a standard
parabolic, take entire scalar coefficients, a function `E` of the
parameter and a set `DE` of parameters. Assume that for every adelic
point `g` the scalar function `λ ↦ E(λ)(g)` is meromorphic on the whole
parameter space in complex linear coordinates with holomorphy domain
`DE` (`IsMeromorphicInCoordinatesOn`), so that `DE` is open, dense and
common to all `g`. Assume also that `E` agrees with the weighted sum of
the series on the standard regular chamber. Then the theorem lifts the
restriction of `E` to any compact set of imaginary parameters in `DE`
continuously into a single fixed-level uniform-growth space. The global
meromorphy is what identifies `E` on `DE` with the continued sum.

The continuation premise is the local Fréchet formulation of
Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*
(2024), Theorem 2.3(1) and the Corollary in §8.6, p. 226. Lapid,
*On Arthur's asymptotic inner product formula of truncated Eisenstein
series* (2011), §2, pp. 311–312, uses the standard coroot chamber and
states the Working hypothesis for fixed inducing forms. The lift here
is a consequence for finite holomorphic combinations, including those
whose individual summands have poles on `DE`.

The proof forms the standard root presentation for the actual parabolic.
`exists_isRegularParameter_of_coroot_lt` compares its regularity
condition with that of the standard coroot chamber. The continuations
of the individual Eisenstein series give local scalar meromorphic data
by evaluation. `exists_isMeromorphicOn_of_local` gives a common open
dense domain for all evaluations of each summand. The finite weighted
sum is meromorphic on the intersection of these domains. For a large
threshold, its scalar evaluations agree with `E` on the intersection
with the open nonempty regular chamber. Scalar meromorphic uniqueness
then gives agreement on the full common domain with `E`.

`compactHolomorphicCombinationGrowth` removes the common denominator
on the holomorphy domain and glues the local growth-space lifts over
the compact set in complex coordinates. Composing with the real linear
imaginary-parameter map gives the claimed lift in the supplied real
coordinates.

[Bernstein–Lapid journal article](https://doi.org/10.1090/jams/1020)
