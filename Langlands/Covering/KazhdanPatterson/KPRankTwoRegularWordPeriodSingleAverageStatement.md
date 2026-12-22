# Truncated periods for mixed words with one ordinary split average

`KPRankTwoRegularWordPeriodSingleAverageStatement` compares the ordinary and covering
geometric periods in rank two and twist zero, for any positive cover
degree $n$. Use a number field with compact additive adelic quotient,
the specified covering data, a translated height cutoff $J(r)$ and
compatible measures on the determinant norm-one group, its rational
quotient and the split centralizers. Choose a Haar measure $α$ for the
split coordinate.

Take a finite set $V$ with tame complement. At $V$ take ordinary
Schwartz–Bruhat functions and matching anti-genuine functions as in
`KPSelectedStarMatch`. The continuous compactly supported anti-genuine
kernel on the full cover factors into $b$ on the pure infinite cover
and the finite tensor determined by these covering functions, with the
standard factors elsewhere. The closed support of $b$ lies over the
regular semisimple locus at every infinite place. Assume its Weyl-ratio
pullback is the function of a smooth compact ordinary kernel.

For each mixed word $l$ outside $V$, insert `tameLetters l` into the
full covering kernel and use `kpJointWordLinear` on the finite ordinary
tensor. There are continuous compactly supported tests $F,U$ equal to
the resulting split averages, with the ordinary average taken in the
infinite source and the covering kernel divided by $n$ before averaging.
They satisfy `KPRegularOrbitBalance`, including the formula for the
finite weighted differences.

Let $z$ be any complex scalar, $M=z\,\mathrm{jointMomentScale}(V,l)$ and
$c$ the split degree factor divided by $2n$. Write $p$ for the sum of
ordinary split orbital integrals over `splitPairsOver (ordinaryClasses K F)`.
For a finite set $S$ of finite places write $q_S$ for the corresponding
sum with weights at each infinite place and each member of $S$, summed
over those places. Write $t_S$ for the sum of ordinary minus projected
weighted integrals over `splitPeriodPairs C F U` and places in $S$.
These are ordered pairs with the measures and translated weights in the
statement. For all sufficiently large $S$ under inclusion,
$$
 B=-M c\big((n-1)q_S+t_S\big)
$$
has one common value. Evaluate `ordinaryJointPeriod` with scalar $z$
using the unaveraged infinite source $a$. It averages $a$ once in its
definition. This ordinary period, minus
$Mn$ times the covering period of $U$ on $J(r)$, minus
$2rMc(n-1)p$, tends to $B$ as $r$ tends to positive infinity. The
threshold in $S$ may depend on the word.

This formula combines the orbital comparison for inserted words with
regular class support and the affine period formula. Uniqueness of the
limit gives stabilization of the displayed combination of weights.

In [`KPRankTwoRegularWordPeriodStatement`](KPRankTwoRegularWordPeriodStatement.md),
the argument of `ordinaryJointPeriod` is the split average $A$ of $a$.
The definition of `ordinaryJointPeriod` then averages $A$ again.
