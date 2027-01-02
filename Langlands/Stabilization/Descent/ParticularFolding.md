# The particular host at saturation

`DescentGeometry.ParticularFoldingStatement` is a derived comparison
between the particular triplet of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, III.6.2, pp. 379–382, and the
geometry of descent in vol. 2, VII.1.1, p. 749, and VII.3.3, p. 790.
It assumes a realized row, a valid cycle on that row, particularity of
the input triplet, and saturation of the cycle's reduction at the
dimension of the simply connected group.

The conclusion gives `Folding` with the shape of this reduction and
`FullCentre` on the original source coordinates. It also specifies how
to recognize the shape for **each** presentation `h` of the particular
triplet. There must be a compatible pinning and an alignment with the
model, geometric root datum and base of the given row.

`HostComponent` records an embedding of the extension of `h` into the
algebraic closure. Its fibre under the alignment's first label is
exactly the chosen factor. In the second diagram, `fixer i` stabilizes
the set of simple root indices in the connected component of `i`.
Its elements may permute the vertices within that component. This
setwise stabilizer is the pointwise stabilizer of the embedded field,
and its fixed field is the image of the embedding.

At saturation the reduction has period one and the reduced roots
exhaust the row, so the relevant comparisons concern one turn and the
full simple base of the factor. The second label identifies the roots
and the simple roots with those of the split pinning of `h`. Both
identifications intertwine the permutations, and the latter preserves
the Cartan pairings. The order of the simple permutation agrees with
the order on all root indices of `h`. Finally `presentation` asserts
the prescribed shape using these pairings and this order on the host.
This module states the comparison and gives no proof.
