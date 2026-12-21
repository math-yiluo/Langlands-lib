# Existence of the compact bottom and refinement of the covered family

`CompactModuleProjection` records an irreducible compact type on a small vector
space, together with its inclusion into a module of the compact pair and a
projection back. Both maps intertwine the group actions. The projection also
intertwines the Lie actions by uniqueness of the differential.

For a nonzero vector, `exists_detecting` chooses a simple submodule of its
cyclic group algebra module. Compact semisimplicity extends the identity of
that submodule to a retraction on the whole module. A retraction killing the
vector would kill its cyclic module and hence the nonzero simple submodule.
Finite coordinates put the simple representation in universe zero, and the
summand differential gives it the compact pair structure.

For a fine label, `exists_compactBottom` applies this construction to a
nonzero value of the intertwiner from `VoganBottomExtension`. Composing with
the projection preserves the determinant twist and the annihilation by the
compact nilradical. This produces a compact bottom type for every fine label.
`coveredFamily_decomposition` then applies `refined_of_bottom_existence` from
`VoganCompactResolution` to obtain the refined standard decomposition for the
covered family of any theta-stable data. This argument uses the compact
resolution to pass from the compact bottom to the standard summands.
