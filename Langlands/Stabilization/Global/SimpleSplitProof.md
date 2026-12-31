# Proof for the linear charts of split unitary groups

`simpleSplit` proves [SimpleSplitStatement](SimpleSplit.md). It fixes the
ordering of the target blocks and reindexes the source display. The
bijection `order` sends each target pair to the source pair prescribed by
`B.perm`, interchanging the two labels precisely when `B.sign` is nonzero.
It fixes the residual slot, even when the residual width is zero.

Write $D$ for the pinned inverse transpose. A source pair $(a,b)$
displays $(a,D(b))$. For sign zero these blocks stay in order. For sign
one `transport` produces the pair $(D(b),D(a))$, whose displayed blocks
are
$$
(D(b),D(D(a)))=(D(b),a)
$$
by `glTwist_glTwist`. Widths agree by `B.size`, and `dual_cast` shows
that duality commutes with transport across this equality. This proves
`read_blocks`. In `change_display`, the slot bijection and the induced
bijections of finite axes give a display of the original matrix with
exactly the new list of blocks. Distinct slots stay distinct, so the
entries between them still vanish. The given target display now witnesses
`Reorders` together with this new source display.

If $a,b$ are the axis bijections of two displays of a common list for
$g,h$, take $\sigma=b\circ a^{-1}$. By `permutation_conjugate_entry`
the entry of $P_\sigma g P_\sigma^{-1}$ at $(b(i),b(j))$ is the entry
of $g$ at $(a(i),a(j))$. This agrees with the corresponding entry of
$h$ within a block, and both are zero between different blocks.
Induction on `Relation.EqvGen` uses the identity permutation for
reflexivity, inverses for symmetry and the product $\tau\sigma$ for a
change by $\sigma$ followed by one by $\tau$.

Finally assume [SimpleRationalStatement](SimpleRational.md) and
`SimpleClassical.Charts` for `Reorders`. The unweighted identity symmetry
represents $1$, and the top group isomorphism is surjective, giving
coverage by the first part of the rational criterion. Its injectivity
gives faithfulness. The permutation conjugacies give the repeated-chart
and lower symmetry conjugacies. The remaining conditions on the twist,
central character, projections, relevance and weights come directly from
`Charts`. This establishes `RationalGeometry`, so the second part of the
criterion yields `Z.SimpleGeometry e`.
