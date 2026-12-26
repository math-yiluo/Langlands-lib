# A pinned adjoint group for a given Levi

`PinnedLeviExtensionStatement` is an algebraic group assertion used to
realize the compact torus action of Waldspurger, *Le lemme fondamental
pondéré pour l'endoscopie tordue*, §5.4, p. 155. The statement isolates
the extension of a chamber on the covering Levi. It is a derived
formulation of the geometric input to that argument.

Let $F$ have characteristic zero and $K$ be an algebraic closure. Let
$H$ be semisimple over $F$. Suppose $i$ identifies a group $M$ with the
scheme centralizer of an $F$-cocharacter of $H$. The pinned data on
$M$ over $K$ have rational torus and Galois-stable chamber, expressed by
`M.RationalChamber`.

The assertion asks for pinned data $N$ and a `LiePinnedCover` from
$M$ to $N$. The intermediate semisimple group is identified with $H$
by an $F$-isomorphism carrying $i$ to the covering inclusion. Its map
to the adjoint group of the construction is a central isogeny. The
inclusion of the pinned torus commutes with projection already over
$F$. The simple roots of $M$ are restrictions of the specified simple
roots of $N$, with Galois-stable image. The `Face` witness requires a
dominant cocharacter on the split torus of $N$ with exactly those
simple roots vanishing and identifies the base-changed Levi with the
full preimage of its centralizer. The witnessing cocharacter need not
be the original one.

This formulation allows a separate ambient group for each twist while
keeping the pinned Levi and its map into that group fixed. It concerns
the torus and root data and imposes no compatibility of chosen root
vectors. It does not include integral models or measure normalizations.
