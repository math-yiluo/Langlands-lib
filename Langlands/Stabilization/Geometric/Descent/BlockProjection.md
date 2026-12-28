# Central projection after assembly of the invariant blocks

The measure convention and central projection are those of Arthur,
*A stable trace formula I. General expansions*, §1, (1.4), and §2,
pp. 27–30, (2.4)–(2.6). The elliptic support conditions use §7, (7.3).
The application is the choice of invariant distributions for the
Jordan decomposition in *A stable trace formula II. Global descent
formulas*, §1, pp. 11–16, and the rational sum (2.8).

## Reading an orbital coefficient

Let \(v\) be the ordinary elliptic input distribution of a part and
\(A_a\) its prescribed orbital vector for a class \(a\). Under
`EllipticInputs`, `orbital_remainder_iff` characterizes the coefficient
of \(A_a\) as the unique \(z\) for which \(v-zA_a\) belongs to the
span of the other orbital vectors of the part. Indeed membership forces
the coordinate at \(a\) to vanish by injectivity of the orbital
indexing. Conversely, after subtraction of the correct multiple, all
remaining nonzero entries are orbital by the input support condition
and their classes differ from \(a\).

Assembly preserves \(v\), \(A_a\), the span in this criterion and
the elliptic input conditions. Thus `onBlocks_aEll` gives equality
of the ordinary elliptic coefficients at corresponding orbital indices.
This step uses support because a change of the nonorbital vectors
could otherwise contribute to an orbital coordinate.

## Relabelling the projection

`InvariantRow.relabel` keeps the lift, quotient measure, ratio and raw
scalar whenever all orbital forms agree between two bases on the same
test space. The individual integral identity follows by substitution.
`InvariantExpansion.relabel` keeps the finite index type and every
rational pair. Equality of orbital labels reduces to equality of
orbital classes by injectivity in both bases. The levels, coverage
and uniqueness conditions therefore remain valid.

`RawInvariant.Projection.relabel` takes a finite expansion forward and
pulls each proposed expansion back to verify the universal projection
identity. Masses, including the unit stabilizers, are unchanged. With
`onBlocks_aEll` this gives `RawInvariant.onBlocks_projection`, an
equivalence for an arbitrary assembled family of blocks.
