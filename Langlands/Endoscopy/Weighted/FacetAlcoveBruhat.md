# Uniqueness with two pointwise alcove fixers

`Chart.Lifts.unique_doubleCoset` concerns a realization of a transport,
a position defining the reduced Iwahori–Weyl group and two regular
positions defining the left and right pointwise fixers in `FacetHeckeFormula`.
If two lifts lie in the same double coset, their affine motions agree.

For a position in the right alcove, the right factor fixes the position,
so the left factor carries its first image to its second. The displacement
between these images is a difference of invariant displacements by
`Chart.Realizes.iwahoriWeyl_displacement`. The rigidity of the left
alcove fixer (`Chart.Carries.one_of_mem_alcoveFixer`) and uniqueness
of the target for invariant displacements (`Chart.Carries.target_eq`)
therefore give equality of the images. This is the application of
`Chart.Carries.eq_of_mem_alcoveFixer` in the proof.

The motions now agree at the right base position and at a small positive
step from it towards any position. By `Transport.iwahoriWeyl_affine`
they agree at that position. They fix everything outside the positions
by the definition of the group.

`Chart.alcoveCell` collects the double cosets through lifts of one
motion. To prove `Chart.disjoint_alcoveCell`, move the outer factors
of one of two factorizations to the other and apply
`Chart.Lifts.unique_doubleCoset` with the same left and right subgroups.

`Chart.bruhat_of_normalizer` packages the result with existence. It takes
as hypotheses a factorization of the given group element through a
normalizer representative and existence of a lift index for every
normalizer representative. This gives membership in a cell, whose index
is unique by disjointness.
