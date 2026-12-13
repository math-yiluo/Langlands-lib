# Local orbital transfer with nonzero power coefficient

For $x\in\mathrm{GL}_2(F)$ write $p(x)=(a,d)$ with $a=\mathrm{tr}(x)/2$ and $d=a^2-\det x$. These are `kpRankTwoParameters`. For a pair $p=(a,d)$, `kpRankTwoSlope` is the upper right entry $B_n(p)$ of

$$
\begin{pmatrix}a&1\\d&a\end{pmatrix}^{n}.
$$

Over a characteristic-zero field the traceless part $X=x-aI$ satisfies $X^2=dI$. Thus expansion gives $x^n=A_n(p)I+B_n(p)X$ with the same coefficients as for the displayed representative.

## Local matching

`KPRankTwoTransferOn P` uses the hypotheses of [rank-two orbital transfer](KPRankTwoOrbitalTransfer.md) including the even degree, inverse Hilbert pairing, twist zero, local splitting and faithful coefficient character. Given any Schwartz–Bruhat test on the cover and a pair $p=(a,d)$ with $a^2-d\ne0$ satisfying $P(F,n,p)$, there must exist a linear Schwartz–Bruhat test and a neighborhood of $p$ on which the [matching identity](KPRankTwoLocalMatching.md) holds. This means the same linear test works for all $x$ with parameters in that neighborhood and $x^n$ regular semisimple, for every regular right-invariant quotient measure. The covering test is projected by the sum with weights $\epsilon(z)/n$ as in `KPRankTwoMatching`. The neighborhood can depend on the covering test. Its other points need not satisfy $P$.

`KPRankTwoAffineTransferStatement` takes $P$ to be $d=0$ or $B_n(p)\ne0$. At $d=0$ the coefficient is $na^{n-1}$, nonzero under the stated assumptions.

This is an internal local version of the orbital transfer problem. A nonvanishing coefficient allows recovery of the traceless part from the power and the parameters. This suggests localizing the pullback in `KPStarPullbackTest` and extending the Weyl factor ratio and sign across repeated roots. This module states the local result.
