# Weyl transport on the order-preserving upper blocks

Let \(B\) be a block shape and \(e\) a permutation, with target block
\(i\) drawn from source block \(e(i)\).
`sourceNoninversion` selects source upper block pairs whose order remains
upper in the target. `targetNoninversion` selects target upper pairs that
come from source upper pairs. These conditions are expressed as the
complements of inversion conditions. A permutation takes distinct
blocks to distinct blocks, so on upper pairs the complements express
strict order preservation.

`noninversionPairEquiv` matches the selected target pairs to their source
pairs, and `noninversionEntryEquiv` keeps each row and column position
inside its block. `scalarRadicalPattern` fills the specified upper
blocks, with zero elsewhere above the diagonal. Grouping the scalar
coordinates into rectangular blocks gives the same matrix through
`radicalPattern`.

`titsLift_conj_scalarRadicalPattern` computes conjugation by the Tits
lift on the source pattern. At a selected target entry it reads the
corresponding source entry and multiplies by the two original coordinate
signs. The other off-diagonal entries vanish and the diagonal blocks
remain identities. The proof uses the entry formula for conjugation and
the upper, lower, and diagonal entry formulas for the radical matrix.

With a measurable negation and a sigma-finite scalar measure invariant
under negation, `measurePreserving_signedNoninversionReindex` transports
the product of copies of that measure to the product on the target
positions. Reindexing preserves the product. At each coordinate the
product of the two signs is a power of \(-1\), so the remaining
coordinate map is either the identity or negation.

## Provenance

The transport follows from `titsLift_conj_entry` and the scalar and block
coordinates in `Langlands.Group.GL.BlockRadicalEntryMeasure` and
`Langlands.Group.GL.BlockRadicalShear`.
