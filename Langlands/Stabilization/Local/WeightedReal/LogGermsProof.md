# Weak decay and logarithmic factors

`logProduct` proves `LogProductStatement` of
`Langlands.Stabilization.Local.WeightedReal.LogGerms`, the observation at the
end of Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), V.6.1, printed p. 565: if $u$ is weakly equivalent to
zero and $v$ lies in the space of logarithmic functions, then $uv$ is weakly
equivalent to zero. Their justification is that a function of logarithmic
growth times a function decaying like $\|H\|^r$ decays like
$\|H\|^{r-\epsilon}$ for every $\epsilon>0$. The factors on printed p. 564
use the ordinary real absolute value and natural logarithm, as does
`factor`.

## Estimate for one factor

Let $x=r\alpha(H)$ and $y=|\exp(x)-\exp(-x)|$. For $x\ge0$, the inequalities
$\exp(x)\ge 1+x$ and $\exp(-x)\le1$ give $y\ge x$. For $x\le0$ interchange
$x$ and $-x$. Hence $|x|\le y$ for every real $x$; this is the private lemma
`exp_difference_bound`.

On the regular set $\alpha(H)\neq0$ and $r\neq0$, so $y>0$, and $y$ tends to
zero as $H$ tends to zero. On the cone with angular constant $c>0$ we have
$|\alpha(H)|>c\|H\|$, hence
\[
 y\ge |x|\ge |r|c\|H\|.
\]
For every $t<0$, Mathlib's `isLittleO_log_rpow_nhdsGT_zero` gives
$\log(y)=o(y^t)$ as $y\to0^+$, so $|\mathrm{factor}(H)|=|\log y|=O(y^t)$
along `approach R a c`. The negative power reverses the last inequality, so
$y^t\le (|r|c)^t\|H\|^t$. Thus `factor_bound` states that for every $c>0$
and $t<0$ one factor is $O(\|H\|^t)$ along `approach R a c`; the constant
may depend on $c$, $r$ and $t$.

## Passing to the algebra

`WeaklyZero.mul_factor`: if $u=O(\|H\|^s)$ for one $s>0$ along every
`approach R a c`, multiply by the bound of `factor_bound` with $t=s/2-s<0$.
The product is $O(\|H\|^s\|H\|^{s/2-s})$, and $\|H\|^s\|H\|^{s/2-s}\le
\|H\|^{s/2}$ (Mathlib's `Real.le_rpow_add`). The new exponent $s/2$ does not
depend on $c$, so $u\cdot\mathrm{factor}$ is weakly zero. This is the
argument of the source with $\epsilon=s/2$.

`WeaklyZero.add`: a sum of weakly zero functions is weakly zero with the
smaller of the two exponents, since on $\|H\|\le1$ a larger power of
$\|H\|$ is bounded by a smaller one (private lemma `lower_bound_exponent`).

`logProduct` applies `Algebra.adjoin_induction` to the generated complex
algebra `logFunctions R a`, proving for each $v$ the claim for all weakly
zero $u$ at once. The generator case is `WeaklyZero.mul_factor`. For a
constant $z\in\mathbb C$, $u\cdot z=z\,u$ keeps the exponent of $u$. For a sum
$f+g$, the claim follows from `WeaklyZero.add` applied to $uf$ and $ug$. For
a product $fg$, first apply the induction hypothesis for $f$ to $u$, then
the induction hypothesis for $g$ to the weakly zero function $uf$.
