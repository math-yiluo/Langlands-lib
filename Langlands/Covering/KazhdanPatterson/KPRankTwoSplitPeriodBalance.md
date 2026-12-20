# Exact balance of the split terms in a compact window

Write $O$ for `ordinaryDiagonalPeriod` and $C$ for `coveringPeriod` on
the same compact subset of the ordinary quotient, with compatible ordinary
quotient measure. The two tests can be any compactly supported continuous
functions on the respective groups. Let $O_0$ be `outsideSplitIntegral`
and $C_0$ be `outsideCoverPowerPeriod`. These retain respectively the
ordinary classes outside the regular split locus and the covering classes
outside the regular split power locus.

Let $L$ consist of the two ordered pairs for each ordinary regular split
class meeting the test, and $L_s$ the subset whose powered entries coincide.
`splitPeriodPairs` is the union of $L\setminus L_s$ with the ordered roots
of all regular split power classes meeting the covering test. Denote this
union by $P$, the ordinary period of a pair by $O_t$, and the ordinary
minus covering difference by $D_t$. The identity `splitPeriod_balance` is

$$
O-nC=O_0-nC_0+
\frac{(n-1)\sum_{t\in L}O_t+\sum_{t\in L_s}O_t+\sum_{t\in P}D_t}{2n}.
$$

The scale $n$ agrees with the regular elliptic root count in
`kpTracePowerClasses.card_roots`. This identity leaves the terms outside
the two split loci unevaluated.

## Derivation

The two class periods vanish off their respective finite class supports
by their defining sums. This allows the regular terms to use a common
index set even when the two supports differ. For the covering period,
`coveringPeriod_eq_sum` gives a finite sum, and `sum_splitPowerPairsOver`
counts each regular split power $2n^2$ times in the ordered sum. This
proves `sum_splitClassDifference` by subtraction. For the ordinary period,
`integral_eq_sum_rationalClassKernel` and `sum_splitPairsOver` give $O_0$
plus half the sum over $L$. Partitioning that sum according to whether
the powers coincide and collecting coefficients gives the displayed identity.
