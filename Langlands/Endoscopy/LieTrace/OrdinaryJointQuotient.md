# One unramified quotient for the ordinary rows

Fix an ordinary context with quasi-split form $S$, endoscopic group $H$
and a chosen identification of a separable closure of the local field
with $K$. `RealizesPointed` specifies a pointed datum on a finite
unramified quotient. Its point is an adjusted point for the ordinary
datum. Its ambient based action induces the given Galois action of $S$,
and its action on the common lattice lifts the Galois action of $H$ via
$\ell$. These last two conditions use the full lattices.

## Construction from integral models

`HasPinnedDualGroups.exists_unramified` assumes characteristic zero, an
algebraic closure $K$, the two pinned complex dual groups and reductive
integral models of $S$ and $H$. It takes the joint image of the Galois
actions on the two pinned lattices, transported to the separable closure.
The splittings are rational, so both Galois actions equal their star
actions. Finiteness, openness of the kernel, and triviality on inertia
follow from the joint action results in
`Langlands.Endoscopy.Nonstandard.UnramifiedActionProof`, the last using
both models. Give the image the discrete topology. Its projections are
simultaneous star actions because every element has a common Galois
preimage. The ambient projection lands in the based automorphism group.
Apply `exists_adjustedPoint` and `HasPinnedDualGroups.exists_pointed`
to obtain the pointed datum and the stated compatibilities.

## Application to rows

`RealizesPointed.star` passes to weights using the transpose of $\ell$.
`RealizesPointed.weight` also expresses the equality in terms of the
action on the endoscopic root datum of the pointed construction.
Given `CarriesRoots`, which follows from the pinned complex realizations,
`RealizesPointed.row` uses the adjusted point's subsystem and
`exists_row_parameter` to give a regular parameter for every ordinary
row on this same quotient. It describes the stable class on $H$ and
the toral targets on $S$ for all elements of that class. It does not
identify transfer factors or orbital integrals.
