# Proof of the support and continuity of character coordinates

The theorem `torusCoordinates` proves `TorusCoordinatesStatement`.
`contract_tmul` first evaluates the tensor product map and the right unit
isomorphism. Over the lifted integer ring the resulting scalar action is
ordinary integer multiplication in the additive notation for units.

Expanding the representation norm as a sum over the Galois group now gives
the $\varphi$ coordinate of the norm of $x\otimes d$ as
$$
\sum_{\sigma\in G}\varphi(\sigma d)\,\operatorname{components}_W(\sigma x).
$$
The infinite part of `components` comes from the idèle product equivalence
and the equivalence between units of a product and products of units. Each
finite entry is the continuous projection at its place. Thus the sum is
continuous by continuity of the Galois action for fixed $\sigma$, and the
product topology gives continuity at all forms together.

If $x$ is trivial at infinity and on all conjugates of $W$, the formulas
for `adeleEquiv` at each place send these entries to one. Every summand
therefore vanishes. Finally, tensor induction reduces the insertion assertion
to a single local unit tensored with a lattice vector. Its image is trivial
at infinity and has a single possibly nontrivial finite entry. As that entry
is outside $W$, the contracted projection is zero. Additivity gives the
induction step.
