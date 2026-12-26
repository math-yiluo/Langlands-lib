# Realizing a matrix conjugation of L-groups

`dualIsomorphismRealization` proves
[`DualIsomorphismRealizationStatement`](DualIsomorphismRealization.md).
Let $x$ conjugate the matrix L-group of a quasi-split group $H$ over a number
field $F$ onto that of $H'$, also quasi-split over $F$. For the given dual
models there is a single $F$-isomorphism $e : H \cong H'$ satisfying
`TorusRealization` for $x$.

The proof applies
[`dualIsomorphismRealizationReduction`](DualIsomorphismRealizationReductionProof.md)
to two theorems.

1. [`StandardModel.matrixMaximalTorusConjugacy`](../StandardModel/MatrixTorusConjugacyProof.md)
   allows the reduction to multiply $x$ on the left by an element of the
   target dual group so that conjugation identifies the embedded dual tori
   chosen from the pinnings. The induced lattice isomorphism identifies
   the root data. A Weyl group correction makes the identification based,
   and the conjugation of the full L-groups gives Galois equivariance.
2. [`GroupScheme.quasiSplitPinnedRealization`](../../GroupScheme/Reductive/QuasiSplitPinnedRealizationProof.md)
   realizes this based, Galois-equivariant identification by $e$ over $F$
   with the prescribed map on the cocharacter lattices of the chosen tori.

For any maximal $F$-torus of $H$, the reduction compares it with the chosen
torus over $\bar F$ and transports the comparison by $e$. The comparison
property of each dual model then identifies the two dual embeddings after
conjugation by $x$ and a further element of the target dual group. This
element may depend on the torus and works for all its dual points.
