# The normalized limit as a regular product at zero

Let $F$ be a number field with compact adele quotient. Both ranks are
$r+1$. Write $D,D_d$ for spectral presentations of $T$ and of the dual
realization of $T'$ respectively. The field and the carriers of the
presentations are in universe zero.

## The product

`IsRegularSwapEvaluation D Dd S φ g x` describes a complex number $x$ at an
adelic matrix $g$. There are irreducible admissible infinite blocks, block
models for the two inducing spaces, finite rectangular Haar measures,
infinite additive Haar measures, finite additive characters with self-dual
measures and a system of normalized presentations regular at zero in the
sense of `IsRegularSwapSystem`. The infinite units are one. The finite
constants satisfy `IsSwapCharacterFactor D r`, and the infinite scales are
positive. A finite list of tensor data expands the input section as in
`IsSwapSourceExpansion`. Using exactly this list in
`blockSwapGlobalNormalizedValue` at zero gives $x$.

This predicate retains the model and regularity certificates. It does not
require the auxiliary Haar measures to agree with the self-dual ones or
specify the relation of their scales. The existence proof uses compatible
measures and scales.

## Realization of the limit

`exists_regularSwapEvaluation_of_unramified` assumes split-centre
triviality for $T,T'$, a section spherical outside $S$, and a presentation
$P_2$ of $T'$. The three presentations have irreducible admissible local
components and exceptional sets contained in $S$. The finite pair choice
for $D,P_2,P_2,D$ uses the standard global additive character and is
unramified outside $S$. There is a single $c>0$ such that for every scheme
point integral outside $S$ there exists a regular evaluation $x$ at its
adelic matrix with `IsNormalizedSwapLimit` equal to $cx$. The assertion
uses the existential normalization of `IsNormalizedSwapLimit`. The
interpretation by the self-pair sign requires contragredience.

The proof follows the construction of the standard archimedean data in
`GeneralLinearResidualBlockSwapFullPointProfile`. It uses
`cuspidalPairPole` and `cuspidalPairBoundaryNonvanishing` for the
completed and partial functions. The local component hypotheses give
admissibility and simplicity for the finite factors. Full joint sections
at the finite base give the joint flat factorization. With this input,
`exists_swapSourceContinuation` gives the section expansion and the
meromorphic identity, with $c$ the nonzero nonnegative outside factor.

The presentations are simultaneously regular at the real parameter one
unit above their common bound. Thus
`exists_regular_blockSwapGlobalNormalizedValue` supplies presentations
regular at zero whose product computes the punctured limit of the earlier
product. The new presentations work for every choice of the tensor data.
`isNormalizedSwapLimit_of_standardProduct` applies to the data in the
meromorphic identity and the same data give the required source expansion.

`exists_regularSwapEvaluation` constructs $P_2$ and the finite pair choice.
It enlarges any prescribed finite set to cover ramification, sphericity,
exceptional sets and integrality of the given point.

## Repeated blocks

For $T'$ the dual realization of $T$,
`pointExclusion_of_regularSwapEvaluation` gives a sufficient condition
for `HasBlockSwapPointExclusion`. Take $D_d$ heterogeneously equal to
$D$, transporting along `dualRealization_dualRealization`. For each
admissible finite set in the theorem and each nonzero Levi evaluation,
suppose every regular product as above is a nonnegative real multiple of
the input value. The proof chooses such a product, multiplies its real
factor by the positive $c$ and applies
`pointExclusion_of_nonneg_normalizedSwapLimit`. The local comparison with
the input remains a hypothesis of this implication.
