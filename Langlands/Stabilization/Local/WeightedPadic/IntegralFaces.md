# Integral cocharacters in every face of a projected apartment

`integralDirections` is the additive subgroup of a flat consisting of
vectors whose apartment images have the form $1\otimes\xi$ for an
integral cocharacter $\xi$. This construction uses only the apartment
map and the flat.

Assume `ProjectedChambers`, which identifies frame heights with their
images under the fixed central projection. Since frame heights span the
flat, the image of the flat is central and fixed by the torus action.
`ProjectedChambers.fixed_central` proves this by induction on the span.
For each height, `FixedCentralProjection.integral_ray` gives a positive
integer $k$ such that multiplying the height by $k/\log q$ produces an
integral direction. Thus the integral directions span the flat, as
proved in `ProjectedChambers.span_integralDirections`.

`ProjectedChambers.face` starts with any vector defining the given face.
On an integral direction, the inner product with a restricted root is
the integral lattice pairing of the original relative root and the
corresponding cocharacter. Therefore the subgroup and restricted roots
satisfy the hypotheses of `Endoscopy.Weighted.exists_mem_posSet_eq`.
That theorem gives an integral direction with exactly the same positive
set of restricted roots. Pulling this membership equivalence back along
restriction recovers the prescribed face of the ambient root set.

The integral cocharacter is central and fixed under the Levi twist by
`central_fixed_of_tmul`. The compatibility of the twist with the torus
action and cancellation of the torus inclusion give fixedness on the
cocharacter lattice itself. Finally `inner_apartmentRoot` reads off its
strictly positive pairings, giving `RealizesRootSet` for the face.
