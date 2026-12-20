# The ascending derivative string

`jacquetAscent` proves `JacquetAscentStatement`. This is the iteration used in
AGIKMS, arXiv:2410.13504v3, §7.4, p. 129, from the full-multiplicity criterion
of Theorem C.4.3, pp. 174–175. The hypothesis of nonvanishing at the first
length can be supplied by `DerivativeSystem.first_nonzero` in case (4a) of
Lemma 7.2.3.

`DerivativeSystem.cot_deriv` first handles one successful derivative. The
criterion gives the multiset `lowerBlocks`, which `first_lowering` identifies
with `residualA` for identical endpoints. The correction in Lemma 7.1.2 is
unchanged at every resulting block by `correction_residualA`. The marked block
moves down two places and keeps its parity. At a collision its value is used
on the common target block. All other target labels read their values from the
same source labels. At length two the positivity assumption rules out an
actual block of length zero, and evenness makes the correction trivial on the
marked class.

The proof inducts on the number of steps above the first length. At the next
step, `next_counts` shows that the block about to be shortened still has
multiplicity one and that its predecessor is absent. The exceptional cases are
therefore impossible. `next_lowering` computes the new multiset. The character
at the block just created is the old value from the next length, which had
not yet moved. The test in `shifted` for all other blocks is unchanged when
the upper endpoint advances by two.
