# Infinitesimal character from slice unitarity

The split-component product identifies `G` with the product of its norm-one group and
its split component. The proof composes the original action with the first projection
and the inclusion of the norm-one group. The resulting action is unitary by slice
unitarity. An invariant closed subspace for this action is preserved by each norm-one
element and by the scalar action of each split-component element, so it is invariant
for the original action. Irreducibility therefore passes to the projected action.
For the split-component product, see Borel–Wallach (2000), Section 0.3.2, printed p. 5.

`isAdmissibleLC_of_isUnitaryOnZeroGroup` applies
`RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary` to the projected action.
The projection fixes every element of the maximal compact subgroup, which is
contained in the norm-one group. An intertwiner into the original action is
therefore an intertwiner into the projected action, and finite dimensionality
passes to its intertwiner space. For the admissibility theorem, see Wallach (1988),
Theorem 3.4.10, printed p. 85.

`discreteSeriesInfinitesimalCharacterReduction` uses the canonical Harish-Chandra
module of the original Fréchet action. It applies the character theorem to this
module using the Hilbert irreducibility, the transferred admissibility, and the
inner-type assumption.
