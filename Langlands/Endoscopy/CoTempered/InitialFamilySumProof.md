# Concatenating presentations by twisted Deligne blocks

`initialFamilySum` proves [`InitialFamilySumStatement`](InitialFamilySum.md).
Fix the same family of bases $\rho_b$ for both summands. If
$\phi \simeq \phi' \oplus Q$ and $\phi'$ and $Q$ have shapes $\Delta$ and
$\Gamma$, respectively, then $\phi$ has shape $\Delta + \Gamma$. Every
parameter of degree zero has the empty shape.

This is the linear algebra step in using the ordinary parameter formulas of
[AGIKMS, §§7.4–7.5](https://arxiv.org/abs/2410.13504v3), which apply
Corollary C.5.2. For example, in §7.5 each copy of the added pair contributes
two length-one blocks with doubled twists $2x$ and $-2x$. The theorem takes
the direct sum and both summand presentations as hypotheses.

## Proof

`InitialFamilyShape.exists_presents` lifts the two shapes to multisets $D,G$
of triples $(b,c,d)$ with $c$ the doubled twist and $d$ a positive Deligne
length. The triples index the matrices `shapeBlock F E ρ`. The map
`initialLabel` reads $d$ as a natural number. Since multiset mapping preserves
addition, $(D+G).\mathrm{map}(\mathrm{initialLabel})=\Delta+\Gamma$,
including all multiplicities when the same triple occurs on both sides.

`Presents.add` combines the two presentations on the block diagonal.
`isBlockSum_iff_simConj` supplies a single change of basis identifying the
values of $\phi$ with that block diagonal for every source element.
`Presents.congr` transports the combined presentation to $\phi$, and
`initialFamilyShape_iff_presents` converts it back to the required shape.
In degree zero the coordinate type `Fin 0` is empty, so `Presents.zero`
gives the presentation by the empty multiset. The same equivalence gives
the empty shape.
