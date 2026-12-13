# Cuspidal blocks and the support of the KP comparison

The separation of a cuspidal term from proper Levi terms in Mezo, *Comparisons of general linear groups and their metaplectic coverings II* (2001), §13, pp. 574–575, motivates this product criterion. The results here concern the numerical separation once the Euler factors of the blocks are known. Establishing these factors for a given covering trace formula requires additional transfer results.

For a list $c_1,\ldots,c_k$ of positive-rank cuspidal classes, `KPIsobaricBlockProduct` asks for attached systems $s_i$ such that

\[
 P(u_v,X)=\prod_{i=1}^{k} P(s_{i,v},X)
\]

at almost all finite places where the parameters and all the systems are defined. Here $P$ denotes the normalized Euler denominator polynomial. The ranks can vary and the product counts repeated blocks with multiplicity.

* `isobaric` constructs a system for the multiset of the list by taking the finite sum of the $s_i$ and identifying its rank with the rank of the multiset. The Euler polynomial of the sum is the displayed product. `proper` therefore supplies the non-singleton support required of auxiliary terms in `KPSatakeExpansion` when $k\ne 1$.
* `KPHasIsobaricParameters.iff_blocks` also proves the converse with an existential list. Decompose an attached system into its cuspidal systems and discard the finitely many places exceptional for the attached system.
* `KPHasIsobaricParameters.unique` says that agreement of Euler polynomials almost everywhere determines the multiset, allowing different exceptional sets. The two product formulas give equality almost everywhere for the finite sums. Euler constituent recovery from `cuspidalSpectralRigidity` matches their lists by a permutation.
* `separate_singleton` shows that when $k\ne1$, the parameters differ from those of a cuspidal singleton outside any prescribed additional finite set at some place. Otherwise uniqueness would equate multisets of different cardinalities.
