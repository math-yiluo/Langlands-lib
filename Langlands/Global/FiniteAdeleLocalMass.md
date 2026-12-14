# Local masses for integral adelic shifts

Let $Z$ be the ring of integral finite adeles of $\mathbb Q$ with an
additively invariant probability measure. For a monic polynomial $P$ over
finite adeles and $y$ distributed according to that measure,
`ae_eval_ne_zero` says that $P(y)_v$ is nonzero almost surely at each fixed
place $v$. Moreover `eventually_measure_nonunit` gives
$$
\Pr(v(P(y)_v)\ne 1)\le \deg(P)/p
$$
for all but finitely many places, where $p$ is the corresponding prime and
$v$ denotes the multiplicative valuation. These bounds come from counting
roots in a field. The proof of `measure_eval_zero_le` bounds the measure of
the union of the fibers over the distinct roots using `Polynomial.card_roots'`.

For the first assertion the field is the completion. Each point has zero
mass under the component map, because its translates by natural numbers
are pairwise disjoint and have equal measure. For the second assertion the
field is the residue field. The homomorphism `residueAt` is surjective by
`integralFiniteAdelesProductEquiv` and surjectivity of reduction. Its kernel
is closed since the maximal ideal is the compact image of the completed
integers under multiplication by $p$, by `maximalIdeal_adicCompletionIntegers_rat`.
The fibers are translates of the kernel and partition $Z$ into $p$ equal
parts by `card_adicResidueField_rat`. Outside the finitely many places
where some coefficient is nonintegral, the local polynomial reduces to a
monic polynomial of degree at most $\deg(P)$. Its vanishing is necessary for
the failure of the local unit condition.
