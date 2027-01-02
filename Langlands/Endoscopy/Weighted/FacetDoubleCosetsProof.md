# Parabolic double cosets with paired graded motions

The theorem `doubleCosets` proves `DoubleCosetsStatement` by indexing the
two parabolic double-coset spaces by the same finite set. For each index
the representatives induce the same maps
on the grades over the common residue field, both in the given charts
and in the enclosing charts. The argument uses the formulation of the
decomposition in `FacetDoubleCosets`.

## Choosing a common partition

`normalizerCells` applies `normalizerCells_of_covering` from
`FacetCellCovering`. The two applications of `cellCovering` give a finite
cover by cells with realized targets in each field.

The theorem `pairedRealization` replaces each target of either cover
by one realized in both fields. In the field of origin, a
parabolic element carries the old target to the new one, so `cell_eq_iff`
preserves the cell. Appending the two families therefore yields covers
on both sides. For any two indices, `cellOrbitComparison` and the same
criterion identify equality of their cells in one field with equality
in the other. Intersecting cells in a given field coincide. Thus
selecting one index per distinct cell gives a partition in each field,
with the same selection of indices.

## Equipping the representatives with residual actions

`doubleCosets` takes the common targets `c j` of this partition. For
each `j`, `CellTarget.motion` transports the actions of the two original
residual groups along the two grade maps of `c j`. This defines a single
`CellMotion` for the two fields.

In each field `CellTarget.representative` uses the corresponding integral
realization to conjugate the original full fixers and their inclusion.
The representative's group element is definitionally the element of
the realization, so both unique-membership conclusions apply unchanged.
Finally `projection` gives the Levi projection property for each original
fixer at `v`. Applying it again with `(c j).position` gives that property
for each moved fixer, completing both `Cells` assertions.
