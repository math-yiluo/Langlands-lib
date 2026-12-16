# A singleton with larger discrete parameter

`SingleTranslation.RealDualExteriorDominant` gives a bijective reversed
swap for two centered segment quotients on unitary real discrete blocks of
rank two. The second segment has length one. Writing $U_i=\Re x_i+k_i/2$
and $t_i$ for half the weight, the assumption is
\[
 0 \le U_1-U_0 \le t_1-t_0.
\]

The proof combines the one-block and simultaneous exterior translation
arguments. Induct on a natural number strictly greater than
$k_0+2-2t_0$. If this number is zero, the first weight is at least both
$2$ and $k_0$. Reflect the parameters by $x\mapsto-\overline x$. The
bottom of the reflected upper string of the first segment has real part
$-U_0+t_0$, which is at most $-U_1+t_1$. Also
$U_0-U_1<1+t_1-t_0$. Thus `realDualExteriorIteration` applies with the
singleton as the moving block. The centered quotients carry Hermitian
pairings by `segmentQuotientHermitianDual`. Transpose both the reflected
isomorphism and its inverse, then use admissibility to recover a bijective
swap at the original parameters.

For the induction step use `stepOfRank` to raise both weights by one,
keeping both centers fixed. The two inequalities persist and the induction
bound decreases by one. The original upper real part $U_0+t_0$ lies
between $U_1-t_1$ and $U_1+t_1$ by the gap assumption and positivity of
$t_0$. Hence `realDualExteriorTogether` descends the swap supplied by
induction.
