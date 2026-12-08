# The least block scalar modulus in a Jacquet module

`HasKPWeakSupportScalarCut` gives a partition of a weak cuspidal support.
All entries have the same positive rank. One part contains the entries of
least scalar modulus, and the selected block has exactly their total rank.
Every entry of the other part has strictly larger scalar modulus.

`HasKPWeakSupportScalarCut.separates_block_supports` applies when the
inducing factors have weak supports whose sum is the given partition.
The rank sum fixes the cardinality of the support of the selected factor.
If the modulus of its block scalar is the least possible product, all of
its entries have the least modulus. The support multiset in that block is
therefore exactly the least-modulus part. The other factors have separated
weak support.

`isIrreducible_of_minimalScalarJacquetSubquotient` applies this comparison to
a two-block Jacquet module of an irreducible genuine representation whose
weak support admits such a partition. It assumes the product calculus, the
existence of comparison maps of cochain one for positive-rank block shapes,
and a fixed comparison map for the chosen cut. A nonzero subquotient on which
the selected block power acts with the least scalar modulus supplies an
irreducible quotient of the Jacquet module with the same scalar. By first
adjunction the original representation embeds into the induction of this
quotient. The weak supports of its tensor factors sum to the original
support. Exactness then places the original scalar subquotient in the
self-Jacquet module of this tensor, where scalar separation gives
irreducibility.

The argument is derived from the covered support and geometric filtration
used in Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a non-archimedean
local field*, §5.4, pp. 1070–1071, Proposition 5.7, p. 1071, and the proof
of Theorem 7.5, p. 1084. The scalar cut implements the support selection of a
common-endpoint Jacquet computation, as in
Mínguez and Sécherre, *Représentations lisses modulo ℓ de GL(m,D)*,
§7.3.3, pp. 853–854, and Corollary 7.32, pp. 855–856.
