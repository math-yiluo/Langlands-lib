# Powers of a multiplier on the support of a distribution: the proof

`Langlands.Stabilization.Geometric.levelSetPower` proves
[`LevelSetPowerStatement`](LevelSetPower.md). Let $T$ be a continuous
complex-linear functional on the smooth compactly supported complex tests
on the open set $\Omega\subseteq E$, and let $K\subseteq\Omega$ be compact.
The exponent is $m=r+1$, where $r$ is a derivative order bounding $T$ on
tests supported in $K$. It is chosen before the multiplier $b$, the power
$n$ and the test $f$. The other constants below depend on $b$, $f$ and $n$.

## A finite order on $K$

The private lemma `exists_complexCompactOrder_bound` gives $r\in\mathbb N$
and $C\ge0$ with
$$
 |T(\varphi)|\le C\,\max_{i\le r}\ \sup_{x}\ \lVert D^i\varphi(x)\rVert
$$
for every $\varphi$ in the space $\mathcal D_K(E,\mathbb C)$ of smooth
complex functions supported in $K$, regarded as tests on $\Omega$
(`TestFunction.ofSupportedIn`). The right side is $C$ times
`ContDiffMapSupportedIn.supSeminorm ℝ E ℂ ⊤ K r`. The proof follows
`Langlands.HarmonicAnalysis.smoothDistributionCompactOrder` in
`Langlands.HarmonicAnalysis.Distribution.SmoothCompactOrder`, here directly
on complex tests, so real and imaginary parts are not separated. The
inclusion `TestFunction.ofSupportedInCLM ℝ` is continuous and real-linear.
Thus $\varphi\mapsto|T(\varphi)|$ is a continuous seminorm on
$\mathcal D_K(E,\mathbb C)$. `Seminorm.bound_of_continuous`, applied to the
derivative seminorms (`ContDiffMapSupportedIn.withSeminorms`), bounds it
by a constant times the supremum of finitely many of them. Let $r$ be the
largest order occurring.

## The multiplier made global and the multiplied test

The function $b$ is smooth only on $\Omega$.
`Langlands.Analysis.exists_contDiff_cutoff_smul` gives a smooth
$a:E\to\mathbb R$ equal to $1$ on $K$ such that $c=ab$ is smooth on all of
$E$. Then $c=b$ on $K$. Since $f$ vanishes off $K$, $c^nf=b^nf$ everywhere.
The test $g$ of the statement is $c^nf$, an element of
$\mathcal D_K(E,\mathbb C)$ regarded as a test on $\Omega$. It satisfies
$g(x)=b(x)^nf(x)$ for every $x\in E$.

## The rescaled tests have the value $T(g)$

The private lemma `exists_unitDisc_cutoff` takes a `ContDiffBump` on
$\mathbb C$ with radii $1$ and $2$. It gives a smooth compactly supported
$\eta:\mathbb C\to\mathbb C$ with $\eta(w)=1$ for $|w|\le1$. Put
$h(w)=w^n\eta(w)$. This function is smooth with compact support. For an
integer $t\ge1$ let
$$
 g_t(x)=t^{-n}h\bigl(t\,c(x)\bigr)f(x)=c(x)^n\,\eta\bigl(t\,c(x)\bigr)f(x),
$$
again an element of $\mathcal D_K(E,\mathbb C)$. Then
$g-g_t=c^n\bigl(1-\eta(tc)\bigr)f$ vanishes at every point outside the set
$$
 S=K\cap\{x:\ |t\,c(x)|\ge1\}.
$$
The set $S$ is closed because $K$ is closed and $c$ is continuous. So the
closed support of $g-g_t$ lies in $S$. On $S$ one has $c=b$ and $c\ne0$.
The closed support therefore lies in $\{x:b(x)\ne0\}$. The hypothesis on
$T$ gives $T(g-g_t)=0$, that is, $T(g)=T(g_t)$.

## Derivative bounds

Fix bounds through order $r$: $C_h$ for the derivatives of $h$ on all of
$\mathbb C$, $B$ for those of $c$ on $K$, and $F$ for those of $f$ on $K$.
They exist because each derivative is continuous and $h$ has compact
support (`exists_bound_iteratedFDeriv_of_hasCompactSupport`,
`exists_bound_iteratedFDeriv_of_isCompact`). Put $B'=\max(1,B)$. Let
$x\in K$ and $1\le i\le r$. The $i$-th derivative of $tc$ at $x$ has norm
at most $tB'\le(tB')^i$. Mathlib's bound `norm_iteratedFDeriv_comp_le` then
gives
$$
 \bigl\lVert D^i\bigl(t^{-n}h(tc)\bigr)(x)\bigr\rVert
 \le t^{-n}\,i!\,C_h\,(tB')^i .
$$
For $j\le r$, the Leibniz bound `norm_iteratedFDeriv_mul_le` uses
$\binom ji\le2^r$, $i!\le r!$ and $(tB')^i\le(tB')^r$. It gives
$$
 \lVert D^jg_t(x)\rVert\le(r+1)\,X\,t^{r-n},\qquad
 X=2^r\,r!\,C_h\,B'^{\,r}\,F .
$$
Since $n\ge r+1$ and $t\ge1$, $t^{r-n}\le t^{-1}$. The private lemma
`supSeminorm_le_of_forall` turns these pointwise bounds on $K$ into
$$
 \texttt{supSeminorm}_r(g_t)\le\frac{(r+1)X}{t}.
$$
It uses `ContDiffMapSupportedIn.seminorm_top_le_iff`, which needs the bounds
only on $K$.

## Conclusion

For every integer $t\ge1$,
$$
 |T(g)|=|T(g_t)|\le\frac{C\,(r+1)\,X}{t}.
$$
The right side tends to $0$ (`tendsto_const_div_atTop_nhds_zero_nat`), so
$T(g)=0$. This holds for every admissible $b$, every $n\ge m$ and every
test $f$ with closed support in $K$. The exponent $m=r+1$ depends only on
$T$ and $K$.
