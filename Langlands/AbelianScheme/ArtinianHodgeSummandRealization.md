# Realization from a compatible closed differential frame

`artinianHodgeSummandRealization_of_closedFrame` proves the marked
realization proposition when a global free differential frame is
available on each abelian scheme over the local rational base and
its vectors are closed on the chosen charts.

The relative differential frame on an abelian scheme has closed
vectors over this base by the inversion calculation.
`artinianHodgeSummandRealization` uses it to prove the proposition.

The frame classes span the first Hodge step, since the structure
map induces an isomorphism on global functions. The representatives
for the proposed summand give the contraction and coordinate changes
on the pair intersections. Twisted affine gluing gives a smooth,
proper scheme, a finite affine cover, and an isomorphism of its
reduction with the original reduction. Smoothness lifts the marked
identity section. The pointed Artinian group law theorem then gives
an abelian group law, transported to the very same glued scheme.
The marking preserves the identities, so rigidity of pointed maps
gives an isomorphism of abelian schemes.

The inverse marking carries the new Hodge step onto the given
summand. The degree-one pullback for the marking is bijective because
the reduced charts match. Functoriality and the identity comparison
show that its inverse is the pullback for the inverse marking. This
turns the computed image into the prescribed inverse image.

This implements the realization direction of Lan, *Arithmetic
compactifications of PEL-type Shimura varieties*, revised
14 March 2021, Proposition 2.1.6.8, printed p. 136 (PDF p. 164).
The construction uses the square-zero affine gluing and the
corrected Čech pullback in §§2.1.3 and 2.1.6 in the cohomological
formulation.
