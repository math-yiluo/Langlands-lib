# Relative lifts and block changes for widened even orthogonal flags

These results identify the matrix transport of `ArchimedeanEvenPullback`
with the pinned smooth Weyl lifts, for the Levi comparisons of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, §1.7. They apply to the levels `evenLevel` used in the dual
assembly. The label comparison `EvenLift.labels_evenLevel` follows by
computing the exponent on both halves of the standard representation.
For the nonsplit form, `descends_evenLevel` uses the vanishing of the
last entry of the level.

* `splitLift_pullsBack` works over the archimedean fields for two split
  flags with last cuts different from $m$ in dimension $2(m+1)$. This
  excludes the split residual plane, whose last axis may be moved into
  the other GL blocks.
* `nonsplitLift_pullsBack` works over the reals with the nonsplit form,
  including the anisotropic residual plane.

The shared condition `EvenLift.HasBlockPullback` specifies a block map
and residual sign for the given signed permutation and representative. The inverse conjugation by the actual lift representative
restricts to a continuous homomorphism between the special orthogonal
Levis and satisfies `PinnedBlocks.PullsBack` with the given block map and
residual reflection rule. The assertions concern the restriction to the
connected algebraic groups on all field points.

The uniqueness and existence of the block map and sign follow from
`Even.Chart.exists_unique_block` by realizing the two combinatorial
levels with real discriminants $1$ and $-1$ respectively. The proof
checks that the corresponding chart cuts are the widened cuts. For the
split matrix the reflection multiplies the pinned matrix by the last
sign change without a torus correction, by `RootChange.swapLast_mul_matrix`.
This cancels the adjustment of the last sign. For the nonsplit matrix
the last coordinate is fixed by the permutation and the sign at it is
exactly the residual sign, so the two cases agree with the definition of
`nonsplitTits`. Substitution in `evenTits_pullsBack` proves both claims.
