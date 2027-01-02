# Single blocks for the selected joint labels

`criticalJointBlocks` proves `CriticalJointBlocksStatement` by comparing the
chosen joint eigenvector with its image on the linear group. The input
`LinearWeilData` supplies the group identification, the determinant twist
and the scalar normalization at the standard diagonals. The Gram class
hypothesis and the cuspidal polynomial hypothesis are retained.

The degree is positive by `HeckeParameter.positive`. The given level of
`J` supplies both the adelic levels used in `criticalWeil` and compactness
of the outside subgroup. The twist is trivial on that compact subgroup.
A nonempty selected part yields an irreducible subspace and a nonzero
outside-fixed eigenvector. Untwist and transport by `canonicalWeilIsometry`.
Surjectivity of the group identification gives an irreducible subspace of
the linear action. Apply `criticalString` there and take a cuspidal label
for the resulting divisor of the degree.

Exclude the exceptional sets of the local factors, the string and the
cuspidal polynomial identity. For a place above a remaining base place
off the level, the transported vector is spherical. Its transversal sum
at the base place has eigenvalue given by `J.satake`, by injectivity of
the one-place insertion and the joint eigenvector equation. Thus for
**each** lift of this particular family value, `Coordinates.polynomial`
identifies the block characteristic polynomial with the twisted string
polynomial. The identity `string_polynomial` from `CriticalSatakeProof`
rewrites it into the polynomial of the indicated block. No surjectivity
of the Satake parametrization is used.

This proves `HeckeLevi.DiscreteBlocks` for the given display. With block
separation, `empty_of_nonsimple` and `main_sum_zero` give the two vanishing
assertions for parameters of cardinality greater than one. They concern
the main term alone.
