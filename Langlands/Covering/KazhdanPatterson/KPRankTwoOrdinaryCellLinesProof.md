# From the ordinary smooth cutoff to complementary cell integrals

`kpRankTwoOrdinaryCellLines` proves `KPRankTwoOrdinaryCellLinesStatement`.
Use the maximal compact and coroot ray of `kpRankTwoOrdinarySmoothCutoff`.
The pullback to the ordinary quotient is `splitQuotientCutoff` at the
identity. Its sets are compact, hence measurable in the Hausdorff quotient.
Eventual membership of each point and finiteness of the quotient measure
give convergence of the complementary measures to zero.

The initial restricted test is smooth by `kpLinearRestrictedTest_regular`.
At an outside place, the local chart sends the integral subgroup to the
spherical subgroup, so `kpLinearRestrictedTest_left` gives the required
invariance. Its ordinary action is the prescribed restricted operator.
Apply the smooth cutoff result once to get a single correction $J$ for
all words.

Write $D_l(r)$ for the discrete cutoff trace and $O_l(r)$ for the
`ordinaryJointPeriod` with scalar one. For each word, `kpOrdinaryWordConvolution`
presents its operator by a continuous compactly supported joint test
with multiplier $M_l$. Passing back through the adelic chart gives
`jointPeriodTest`. Its canonical period integral converts to the ordinary
one by `jointPeriod_cutoff`, introducing the split scale $c$ and one
split average of the infinite kernel. Translation by the identity leaves
the cutoff unchanged. The resulting equality is

$$
c\,(D_l(r)+J(r,l))=O_l(r).
$$

Trace class passes to the word by `discrete_word_traceClass`.
By `ordinaryCutoffTrace_tendsto`, $D_l(r)$ tends to the discrete trace
$d_l$. For the scaled complementary cell integral $F(r,l)$ of the
statement, `kpOrdinaryWordCell` gives $O_l(r)-F(r,l)\to c d_l$.
Subtracting the two limits gives $F(r,l)-cJ(r,l)\to 0$.

Apply this last estimate to each of the three words in the squared
discriminant. The linear combination of the errors tends to zero.
Multiplication by $c$ rescales the slope for each word and the common
limit trace by `LineTrace.scale`. This transfers the discriminant
asymptotic of $J$ to $F$.
