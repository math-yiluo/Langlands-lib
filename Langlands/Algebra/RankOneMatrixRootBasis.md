# A basis for the positive Witt root algebra

The positive matrix positions for two distinct Witt coordinates `a`
and `b` are `(a, b)`, `(a, i)`, and `(i, b)`, with `i` outside
`{a, b}`. Restriction to those entries is a linear equivalence, with
inverse obtained by filling all other entries with zero.
`positiveRootBasis` takes the coordinate basis through this equivalence.

The central basis vector is `E a b`. Within each degree-one family the
bracket vanishes. The bracket of `E a i` with `E j b` is `E a b` for
`i = j` and zero otherwise. For any diagonal matrix with entries `f`,
the bracket with a unit in position `(i, j)` multiplies that unit by
`f i − f j`. These identities follow from the multiplication rule for
matrix units.
