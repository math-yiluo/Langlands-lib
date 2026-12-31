# Rational chamber representatives and contraction from projected heights

`ProjectedChambers` expresses the compatibility between a chamber frame
and a fixed central projection. The Levi and the ambient group share a
maximal split torus through the given inclusions. The apartment roots are
the images of all ambient relative roots. The projection has positive
period, the torus action comes from an inner correction of the Levi twist,
and the apartment map takes each frame height to the projected height.

## Hitting every chamber

`ChamberFrame.exists_regular_height` first finds an unrestricted rational
point with height in a prescribed open chamber. The height image is an
additive subgroup spanning the flat by the frame axioms. Apply
`Endoscopy.Weighted.exists_mem_inner_mul_pos` to this subgroup and the
finite set of restricted roots, using a regular representative of the
chamber. Every nonzero restricted root has the same strict sign at the
resulting height. A root with zero restriction vanishes throughout the
flat, so the positive set is unchanged and the new height is regular.

## Passing to fixed central points

`ProjectedChambers.ray` applies `FixedCentralProjection.integral_ray` to
an arbitrary rational point. The resulting cocharacter is central and
fixed by `central_fixed_of_tmul`. Evaluating the equality of vectors
on a relative root shows equality of strict signs, since the integer
multiplier and the logarithm of the residue cardinality are positive.
Evaluating on the restrictions of fixed characters gives the common
height multiplier on those characters.

`ProjectedChambers.chambers` evaluates this cocharacter at the inverse
of a uniformizer. By `chamberPoint_height` and separation by fixed
characters the new height is a positive multiple of the old one.
Regularity and the positive set are preserved. The new point is central
and fixed by `chamberPoint_central` and `chamberPoint_fixed`.

## Testing contraction

For a fixed central point, `ProjectedChambers.contracts` compares the
cocharacter of its ray with the cocharacter defining a scheme parabolic
with the same positive set. By `RealizesRootSet.unipotent_eq` their
unipotent functors agree. The point identification in `DynamicChamber`
and `central_contraction` now give the desired equivalence with convergence
under repeated inverse conjugation. The common multiplier furnished by
`ray` supplies the height hypothesis of `central_contraction`.
