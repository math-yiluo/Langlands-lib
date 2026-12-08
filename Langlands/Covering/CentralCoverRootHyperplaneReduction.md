# Root-hyperplane singularities from one continuation on the cover

`Langlands.Covering.CentralCoverRootHyperplaneReduction` reduces
`CoverRootHyperplaneSingularitiesStatement` to the existence of two continuations with
local root denominators. The parabolic, Weyl, and covering data are those of the target
statement, and the original series and integrals are functions on the covering `E`.

## Existence of continuations with root denominators

`CoverIntertwiningRootHyperplaneContinuationStatement` asks for a finite sum of fixed
functions on `E` with scalar meromorphic coefficients on a common domain `D`. At sufficiently
regular parameters this sum equals the covering intertwining integral. Likewise,
`CoverEisensteinRootHyperplaneContinuationStatement` asks for a pointwise meromorphic
family with common domain `DP` that agrees with the original covering Eisenstein series
at sufficiently regular parameters. `CoverRootHyperplaneContinuationStatement` is their
conjunction.

Each witness has the following local property in linear coordinates `e` at each center
`s₀`. There are a finite set `S` of roots of the unipotent radical, a power `m`, and an open
neighborhood `W` of `s₀`. Multiplication by
`(∏ β ∈ S, r.rootFunctional hA hT β (e s - e s₀)) ^ m` admits a holomorphic representative
on `W` at every `g ∈ E`, agreeing with the multiplied scalar family on its holomorphy
domain there. The roots, power, and neighborhood are common to all `g`. The finite sum
in the intertwining existence statement can use arbitrary fixed functions on the cover.

## Proof of the reduction

`coverRootHyperplaneReduction` applies the two transfer lemmas to the two continuations.
For each transfer, `positiveChamberNonempty` and `exists_isOpen_isRegularParameter` put
both continuations in agreement on a nonempty open set at the larger of their two
regularity thresholds. These facts use the underlying parabolic root data from `G`.

For the Eisenstein series, evaluation at `g` gives two meromorphic scalar functions.
For the intertwining operator, `isMeromorphicOn_sum_mul_or_eq_zero` supplies meromorphy
of each finite sum, with a separate zero case for an empty family. The root product is
continuous since its factors in linear coordinates are affine linear. At each `g`,
`exists_eq_mul_of_eqOn_isOpen` propagates scalar equality on the common holomorphy domain
and extends the equality with the holomorphic representative by density. The same
`S`, `m`, and `W` from the witness then give the local property for the supplied
continuation, as required in the target statement. The two transfer arguments use the
analysis of `Langlands.Global.AdelicRootHyperplaneReduction`.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), pp. 187–234. Theorem 2.3 (6), p. 191, gives the
  root-hyperplane bounds, with the local form for Eisenstein series in the Corollary
  of §8.6, p. 226.
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (1995),
  I.1.1 and I.1.3, for the finite central coverings and their splittings.
