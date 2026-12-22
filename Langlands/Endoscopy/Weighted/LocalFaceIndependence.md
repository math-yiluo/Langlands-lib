# Parabolic descent to an index of rational Levis

Halleck-Dubé, Lemma 16.14, equation (16.2.2), uses a term indexed by a
Levi subgroup on each part of a partition. For a `LocalLieFamily` with
`LocalLevi.Integral`, `localLeviValue` assigns such a local class sum
to each member of the interval of invariant cuts. It uses the original
regular parameter and arbitrary complex coefficients on its Levi classes.
The group, Lie lattice, weights and quotient measures are those of
`faceLeviValue` for a cocharacter cutting out the indicated roots.

Every invariant cut has such a cocharacter by surjectivity of `direction`.
For two choices with the same zero roots, `centralizer_le` in both
directions identifies the dynamic centralizers as subgroup functors.
`exists_face_iso` uses representability to obtain an isomorphism of the
two cell Levis over the ambient group.

For each class the two representatives have the same ambient image.
The two comparisons constructed in `exists_faceMeasures` use the same
original quotient. On Levi points, `faceRow_weight` recovers the ambient
projected weight, and `faceWeight_eq_of_mem` identifies the two weights
there. Thus `CellRow.term_eq_of_presentation` gives `faceTerm_eq`.
Summation gives `faceLeviValue_eq`, so `faceLeviValue_eq_localLeviValue`
holds for every direction cutting out the index.

With `LeviDirections` and `InvariantFrame`, `localBlock_descends` applies
`descends_iff_faceLeviValue`. Every face of the top row therefore has
the prescribed normalized class sum at its Levi. This conclusion concerns
one local block. Splitting products of blocks uses a separate identity.
