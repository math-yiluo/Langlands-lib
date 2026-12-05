# Entry product measures in block radical coordinates

For a predicate \(P\) on the strictly upper pairs of a block shape \(B\),
`RadicalPatternEntries` indexes the individual entries in its selected blocks.
An index consists of a pair \(i<j\) satisfying \(P\), a row in block \(i\) and a
column in block \(j\). The measurable equivalence `radicalPatternCurry` groups
a family of entries into a family of rectangular matrices.

Given a sigma-finite measure \(\mu\) on the scalar space, the block at \((i,j)\)
carries the iterated product `radicalBlockEntryMeasure` over rows and columns.
The theorem `measurePreserving_radicalPatternCurry` pushes the scalar product
measure along `radicalPatternCurry` to the product of those block measures.

The proof checks the inverse map on measurable rectangles in the scalar
product. Its inverse image imposes the same restriction on each entry, now
written as a nested rectangle over the blocks, rows and columns. The
rectangle formula for finite product measures and the product identities
over sigma types and Cartesian products give equality of the masses.
Measurable rectangles determine the sigma-finite product measure.

Over a second countable, locally compact commutative topological ring with
its Borel measurable structure, the block measure is additive Haar if
\(\mu\) is additive Haar. Lean uses the finite product Haar instance
twice, once over columns and once over rows.

## Provenance

The grouping result follows from the definition of the block coordinates in
`Langlands.Group.GL.BlockUnipotentCoordinates` and from Mathlib's
`Measure.pi_eq` and `Measure.pi_pi`. It supplies the passage from scalar
entries to rectangular block measures in the factorization of the radical.
