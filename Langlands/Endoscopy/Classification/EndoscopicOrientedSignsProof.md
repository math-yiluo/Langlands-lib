# Cancellation at the split even orthogonal boundary

`EndoscopicWeyl.Oriented.signStatement` proves the coefficient identity
`Oriented.SignStatement` from `EndoscopicOrientedSigns`. It uses the
merge calculation of `EndoscopicWeylSignsProof` and a sign-reversing
bijection for the two exceptional families in type \(D\).

## Counting all lifts

Fix two target parabolics \(b,c\). A label in `raw b c` consists of a
lift on each side and a merge of their used lists. Usually there is one
lift. At a terminal singleton of a saturated type \(D\) list of length
\(k\), two lifts have length \(k\) and the third has length \(k-1\).
Their signed sum is therefore \((-1)^k\). The lemma `sum_raw` applies
`sum_merges` for each pair of lifts and factors the result into these
two single-list sums.

## Removing inadmissible labels

The sum of the ambient blocks equals the sum of the two used lists. It
is bounded by the sum of the two factor ranks. Thus every raw label
determines an admissible ambient parabolic if the ambient flag is false
or if the rank gap is at least two. For ambient type \(D\) and equal
total rank both factors have type \(D\). The two disjoint families of
inadmissible labels are then

1. labels leaving one ambient coordinate unused,
2. saturated labels of odd combined parity with terminal block size at
   most one.

In the first family one factor uses its full rank, while the other
leaves exactly one coordinate unused. The latter must be a deleted
singleton since canonical type \(D\) lists cannot leave residual rank
one. `restore` puts it back as a separate block and chooses the bit
opposite to that of the full factor. This gives a label in the second
family. Conversely a saturated label uses two full lifts. The empty
merge forces both bits to be false. So in the second family the
terminal pair must be \((1,0)\) or \((0,1)\), and `erase` deletes it
and sets the corresponding lift to `none`. Lists are stored in reverse
order, so this operation removes the head. `restore_spec` and
`erase_spec` prove that these operations are inverse. They change the
length by one, hence `cancel` proves that the sum over both families
vanishes.

## Returning to the rows

`sum_valid` removes the inadmissible labels from the raw sum. The
ambient list and bit of a valid label are uniquely recovered by adding
the paired parts and applying the orientation rule. After expanding the
row counts with `row_sum`, `Finset.sum_bij` identifies the row fibre
with those valid labels. The ambient list has the same length as the
merge, so the signs agree.
