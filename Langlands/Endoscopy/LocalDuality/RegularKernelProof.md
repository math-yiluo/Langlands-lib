# Z-extensions with regular kernel characters

`Langlands.Endoscopy.LocalDuality.regularZExtension` proves
[`RegularZExtensionStatement`](RegularKernel.md) over an arbitrary field $F$.
The proof separates the choice of an auxiliary torus $T$ from the choice of a
finite Galois extension $E/F$ splitting it. Only the second choice determines
which regular Galois set will index the kernel characters.

## Choosing the auxiliary torus

[`exists_auxiliaryTorus_for_zExtension`](../../GroupScheme/ZExtensionExistenceProof.md)
starts with a connected reductive $G$. It constructs a flat surjective central
cover $m:R\times C\to G$ using a central torus $R$ and a simply connected
cover $C$ of the derived group. A maximal torus $T$ of $R\times C$ contains
$K=\ker m$ because $K$ centralizes $T$ and $T$ is its own centralizer. This
inclusion holds on arbitrary test schemes, so it also covers nonreduced $K$.

For any monomorphism $T\to Z$ into an induced torus, let $j:K\to Z$ be the
composite. The [central pushout](../../GroupScheme/ZExtensionPushout.md)
uses the quotient of $(R\times C)\times Z$ by the graph of $j$. The map to
$G$ induced by $m$ has kernel the copy of $Z$ from the last factor, and the
image of $C$ is the simply connected derived group of the quotient.
The lemma gives an actual z-extension `z` together with `z.Z = Z`.

## Using a prescribed splitting field

With $T$ fixed, take any finite Galois $E/F$ splitting $T$. The lemma
[`IsSplitTorus.exists_mono_permTorus`](../../GroupScheme/Torus/PermutationEmbedding.md)
gives a monomorphism into $Z =$ `permTorus F E I` for a finite $I$.
It descends the dual of the lattice surjection sending the coordinate at
$(i,\tau)$ to the $\tau$-translate of the $i$-th basis element of $X^*(T_E)$.
The identity translates already span the target. `permTorus_isInduced` allows
this $Z$ in the pushout.

## The regular action

`permTorus_hasRegularBasis` uses `permTorus_isSplit` and the character
identification `WeilGm.productEmbeddingCharacterEquiv`. The latter identifies
$X^*(Z_E)$ with integer-valued functions on `Coord F E I`, whose elements
are pairs $(i,f)$ with $f$ an $F$-embedding of the top intermediate field
into $E$. Identifying that field with $E$ and using finite dimensionality
turns each $f$ into an automorphism $\tau$. The equivalence `c` sends
$(i,f)$ to $(\tau,i)$.

The proof transports the coordinate basis back to $X^*(Z_E)$ and reindexes
it by `c`. By `permTorus_equiv_symm_galois` and `permRep_single`, $\sigma$
sends the vector at $(i,f)$ to the vector at $(i,\sigma\circ f)$.
By `gal_comp` the new index is $(\sigma\tau,i)$. Thus each copy carries
the left regular action. Rewriting by the equality `z.Z = Z` gives precisely
`HasRegularBasis F E z.Z` for the chosen extension.
