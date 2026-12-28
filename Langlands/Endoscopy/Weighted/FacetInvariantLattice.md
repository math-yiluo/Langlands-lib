# A split torus from invariant integral directions

This is the lattice construction for `GeometricInvariantTorusStatement`. Let
$X$ be the character lattice of the datum and let $U$ be the submodule of
integral directions invariant under every tame operator. A character
$\chi\in X$ gives a functional on $U$ by evaluation. Write $A$ for the
image of $X$ in $U^\vee$ under this map. Invariance gives the same functional
for $\chi$ and for each of its translates.

`rank_eval` proves that $A$ and $U$ have the same rank. The inclusion of $A$
in $U^\vee$ gives one inequality. Evaluation gives an injection of $U$ into
$A^\vee$, since equality on $A$ implies equality on the evaluation functional
of every $\chi\in X$. This proves the reverse inequality by equality of
the ranks of a free finite integral module and its dual. The modules here
are free and finite because they are submodules of free finite modules over
$\mathbb Z$. In `exists_quotient` an isomorphism of $A$ with the characters
of the standard split torus $S$ of this rank gives a surjection
$q:X\to X^*(S)$ constant on tame orbits.

`exists_embedding` realizes a surjection on characters of split tori by a
closed embedding. The surjection admits a section since its target is free.
Realize both maps by homomorphisms of tori. The section gives a retraction
by the fact that characters determine homomorphisms to a split torus.
The resulting monomorphism of underlying schemes is closed by the closed
immersion theorem for a split torus in a smooth affine group. Finally,
`realize` uses the chart's identification of $X$ with the pinned torus's
characters and the base change isomorphism for the characters of $S$ to
apply this construction over the algebraic closure.
