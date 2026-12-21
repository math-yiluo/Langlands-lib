# Dual signs on a symmetric root orbit

This derives the two alternatives in the symmetric orbit calculation of
Kottwitz–Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer*, §3.4, pp. 7–8. `SymmetricPair` includes a signed
coroot, its dual, the orbit torus and a choice of positive signs. It
requires adjointness of the maps of complexes for the arithmetic Tate
pairing and the ambient pairing, with dense Weil image.

For a dual cycle, evaluation on the signed coroot is independent of the
embedding. Indeed Galois acts transitively on embeddings and fixes the
projected point. The opposite embedding has reciprocal coordinate. It
follows that the value is $1$ or $-1$.

`SymmetricPair.pair` evaluates the [change](SplittingChanges.md) at a
fixed scalar $x$. If the coordinate is $1$, the projected point is
trivial because the coordinate cocharacters span the lattice.
Adjointness gives the trivial character on classes of the orbit torus.
The [inverse point isomorphism](RootOrbitEquivalence.md) lifts the
connecting cocycle of $x^{-1}$ to this torus. Its image is the desired
inversion product, so the pairing gives $1$. For the other sign the
[nontrivial evaluation](RootOrbitChange.md) gives $\chi(x)$, where
$\chi$ has the relative norms as kernel.
