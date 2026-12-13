# Local components of the genuine discrete spectrum

Let `C` be adelic cover data in positive rank and let $v$ be a finite place. Suppose a genuine discrete automorphic subspace for `C.ε` is isotypic for an irreducible representation $\tau$ of the twisted local cover, as in the spectral conclusion of `KPTraceComparisonStatement`. Then $\tau$ admits a positive definite invariant Hermitian form, and each local coefficient $a$ acts by the scalar $\varepsilon(\iota_v^{-1}a)$, where $\iota_v$ identifies the global and local groups of roots of unity. This is `KPTraceIsotypicStatement`.

The general lemma `genuine_of_kpIsotypic` takes a nonzero intertwining map from isotypy. Its kernel is zero by irreducibility. The right translations are isometries, so the ambient $L^2$ inner product pulls back to an invariant positive definite Hermitian form. The image lies in the genuine subspace. Thus whenever a group element maps to an adelic coefficient, injectivity forces the same scalar action on the original representation.

`kpTraceIsotypic` applies this lemma to the finite-place embedding. Changing from the twisted coordinates to the local cocycle with parameter $c$ fixes the coefficient. The inclusion into the adelic group sends it to the inverse image under $\iota_v$ by `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding_inl`.
