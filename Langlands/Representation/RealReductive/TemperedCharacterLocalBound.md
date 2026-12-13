# Testing a character on two-sided neighborhoods

`HasSphericalTestBound φ Θ` records the following estimate on a group with a topology. For each neighborhood $U$ of the identity there is $C\ge 0$ such that for every $x$, complex $c$ with $|c|\le 1$, and real $b$,
$$
 \big(\forall y,z\in U,\quad b\le \operatorname{Re}(c\Theta(yxz))\big)
 \quad\Longrightarrow\quad b\le C\varphi(x).
$$
This local test is designed to exploit a bound for compact averages of smoothed traces. It controls a lower bound that persists throughout the neighborhood. By itself it gives no pointwise upper bound on the absolute value at its center.

For inner type and a tempered representation with a regular character function for the trivial split character, `IsTempered.hasSphericalTestBound` proves the test with $\varphi=\Xi_d$ on the norm-one group for any Iwasawa coordinates $d$. When this group is the full group, `IsTempered.hasSphericalTestBound_full` transfers the estimate by `fullSliceEquiv`.

Choose an open identity neighborhood $V$ with $VV\subseteq U$. On the norm-one group take a smooth nonnegative compactly supported bump $a$ at the identity supported in $V$, of integral $m>0$. Extend it to a test function and let $T$ be its trace-class operator. Left translation and Haar invariance identify
$$
 \mathrm{tr}(\pi(g)T)=\int a(y)\Theta(gy)\,d\mu(y).
$$
For $k,l\in K\cap V$, the hypothesis on $U$ therefore gives $mb\le |\mathrm{tr}(\pi(kxl)T)|$ by taking the rotated real part. Integrating on $(K\cap V)^2$, of positive product Haar probability $p$, and bounding by the full compact integral gives $pmb\le C_T\Xi_d(x)$ by `IsTempered.traceAverage_le`. Division gives the claimed constant.
