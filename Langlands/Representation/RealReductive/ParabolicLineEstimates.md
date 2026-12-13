# Estimates for nilradical integrals along an affine split line

The module uses `ConstantTermXiEstimateStatement` as a hypothesis. The model is
Harish-Chandra, *Harmonic analysis on real reductive groups I*, J. Funct. Anal.
19 (1975), §10, Lemmas 1 and 2, printed pp. 130–131 and §16, Lemma 1, p. 145.

`xiDecayWeight d s` is the real function $W_s=\Xi_d(1+\sigma)^{-s}$ on the
ambient group. `RapidXiDecay.bound` gives the estimate $|f|\le B W_s$ on the
zero group for arbitrary real $s$ by first using $\max(0,s)$.
`RapidXiDecay.compact_bound` uses the compact translation comparison at the
same nonnegative exponent to bound $|f(agb)|$ by a multiple of $W_s(g)$
uniformly for $a,b$ in fixed compact sets, provided both arguments belong
to the zero group and the ambient group is of inner type.

For fixed $m\in {}^0L$, apply the spherical estimate at output exponent one.
This gives an $s$ for which $W_s(nm\exp Y)$ is integrable in $n$ and its
integral times $e^{-\rho(Y)}$ is bounded by $C/(1+\sigma(\exp Y))$.
Pointwise comparison gives integrability for continuous $f$ with rapid decay.
Bounding the norm of the integral gives the same normalized bound up to the
factor $B$. Along $Y+tH$ with nonzero $H$ the length tends to infinity as
$|t|\to\infty$. Indeed in finite-dimensional coordinates the norm is at least
$|t|\|H\|-\|Y\|$, and `exists_norm_le_mul_cartanLength_exp` bounds that norm
by a multiple of the length. The normalized integral therefore tends to zero.
