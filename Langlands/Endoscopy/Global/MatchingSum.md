# The normalized global matching sum

This is the finite expansion of the product matching condition in
Arthur, *A stable trace formula I*, §4, pp. 61–65, (4.2)–(4.4) and (4.9).
Use `PlaceMatching.Rows` to specify a regular auxiliary index in each
block. The block at infinity includes every infinite place. Its ordinary
orbital integral acts on the whole joint test. Its representatives are
tuples of local rational conjugacy class representatives and its weight
is the product of the local normalized factors. Each finite block uses
the single local transversal and factor.

For a row $q$ let $P(q)$ be the product of the block transversals and
write $O_p$ for the product of the normalized source orbital forms.
`matchingSum` is the linear functional
\[
  f\longmapsto\sum_{p\in P(q)}\left(\prod_i \Delta_i(q_i,p_i)\right)O_p(f).
\]
The sum is zero if a transversal is empty. `row_sum` uses the joint and
single-place matching identities. To prove `product_eq_sum` we evaluate
both linear maps on pure **block** tensors and distribute a finite product
of sums. Tensor extensionality gives equality on arbitrary tests. This
argument leaves the smooth test in the infinite block intact.
`TransferData.isTransferAt_iff_sum` therefore expresses finite transfer as
equality of the corresponding stable orbital evaluations with these sums,
subject to inclusion of the exceptional set.

For an admissible $V$, `mem_tuples_iff` tests membership of a matching
family in the summation range place by place. `coefficient_eq` separates
infinite and finite places in the product to identify its weight with
`factorAt`. For families localized from an adelic pair,
`Normalization.coefficient_eq_absolute` substitutes the absolute factor
divided by the product of canonical factors outside $V$, using the
hypotheses of `FactorProduct`. This last interpretation requires an
adelic realization. The row expansion itself applies without one.
