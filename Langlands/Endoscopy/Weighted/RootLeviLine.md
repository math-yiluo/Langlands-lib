# The relative line of a transverse root

For the projected coroot in Halleck-Dubé, Lemma 16.22, pp. 161–164,
consider rational Levi subgroups containing the base Levi and the
given root. In `InvariantCut.rootLevi` the least such cut is formed
by closing the base roots together with this root under invariant cuts.
This is a relative construction. The resulting Levi can contain more
absolute roots than the base roots and the chosen pair.

Assume an invariant metric and a root outside the base.
`corootPoint_mem_iff` at the base shows that the projected coroot is
nonzero. At the new cut it puts that vector in the relative space.
To see that the vector spans, `rootLevi_zero` shows that evaluation by
the chosen root has zero kernel on this space. Indeed a vector in the
kernel already annihilates the base roots, so by `flat_closure` it lies
in the flat of the new cut. It is also perpendicular to that flat.
Subtracting the appropriate multiple of the projected coroot therefore
gives zero. This proves `relative_rootLevi` and `finrank_rootLevi`.

Finally any relative line containing the root contains this whole
relative space by minimality and monotonicity. Equality of dimensions
and `LeviSpaces.relative_injective` identify the Levi cuts in
`rootLevi_eq_of_line`.
