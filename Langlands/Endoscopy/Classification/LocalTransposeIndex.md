# Changes of coordinates in matching sums

`MatchingSum.congrTests` transports finite sums of matching tests along
an equivalence of test spaces identifying the matching predicates.
The count and coefficients stay fixed. For a function multiplied by
\(z\) under this change, `eval_congrTests` pulls \(z\) through the sum.

This gives a change of normalization for the transpose comparisons used
in the local application of AGIKMS §5.4 (pp. 102–103). It is an internal
consequence of the test conventions of `LocalIndex` and the finite
presentations of `LocalAubertTranspose`. The correction \(c(G)\) equals
two at the split even orthogonal group in dimension zero and one elsewhere.
`Transfers.row` defines the matching relations in row coordinates from
the point-normalized ones.

* `Transfers.principalSums` leaves the twisted GL test fixed and multiplies
  the connected test by \(c(G)^{-1}\).
* `Transfers.splitSums` leaves the full ambient test fixed. `splitChart`
  multiplies the positive connected test by \(c(G)/(c(H)c(J))\) for
  ordered factors \(H,J\). It leaves the negative test fixed. This scales
  the tensor by exactly the ratio in the definition of row matching.

Both scalars are nonzero. For an Aubert family satisfying `Virtual`,
`principalTranspose_row` and `endoscopicTranspose_row` identify the
respective transpose hypotheses in the two coordinate systems, in both
directions. The comparison on supported tests implies homogeneity of
the virtual trace on connected tests at representative zero. The old
individual traces are homogeneous by linearity of character distributions.

The swap preserves the group index. In the split case `alignmentRow`
keeps the original representative, quotient comparison, ordered keys
and twisting characters. `Alignment.ratio_eq` uses the two key equalities
and injectivity of the group index to identify the factors' groups before
and after swapping. Thus the rescaling on the new test agrees with the
one on every summand at the old parameter and cancels from the comparison.
These equivalences neither construct matching sums nor assert existence
of the virtual character comparisons.
