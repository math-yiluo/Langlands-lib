# Scalar integration and the two quotient averages

Let $F$ be a number field and $n>0$. Use the coordinates $e$ and $s$ of `KPRankTwoPeriodSplit` on the adelic general linear group. Write $N$ for the determinant-norm-one matrix group and $\Delta$ for its rational subgroup. For a compactly supported continuous test $f$ on the adelic scheme points and a Haar measure $\alpha$ on the positive reals under multiplication, `ordinarySplitAverage` is the compactly supported continuous test on $N$ given by

$$
 A_\alpha f(y)=\int f(e^{-1}s(t,y))\,d\alpha(t).
$$

Continuity and compact support follow from `compactIntegralFullFactor` after pulling back along the splitting homeomorphism.

Write $\Gamma$ for the canonical subgroup, $\delta$ for its canonical Haar measure and $c$ for `periodHaarFactor`. For $x,y\in N$, `ordinarySplitAverage_translate` proves

$$
 \int_\Gamma f(e^{-1}(x)\,r\,e^{-1}(y))\,d\delta(r)
 =c\int_\Delta A_\alpha f(xqy)\,d\#(q),
$$

where $\#$ is counting measure. The translated function has compact support on the closed subgroup. The measure formula for `periodCoordinates` and Fubini split the integral into a scalar integral and a counting integral over principal matrices. The identification of principal matrices with $\Delta$ preserves counting measure. Multiplication on the two sides by norm-one elements affects only the second coordinate.

Taking $x=1$ gives `quotientAverage_ordinarySplitAverage` on corresponding representatives. Taking $x=y^{-1}$ gives `canonicalPeriod_ordinarySplitAverage`. Here `canonicalPeriod_mk` allows any representative of the canonical quotient, since a change of representative conjugates the subgroup variable and its measure is invariant under both left and right translations. These formulas derive the quotient and diagonal versions of the same change of variables for comparison of Haar normalizations.
