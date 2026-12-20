# Evaluating signed chamber weights

`Langlands.Endoscopy.Weighted.ChamberWeight.chamberWeight` proves
[`ChamberWeightStatement`](ChamberWeight.md). The two parts are `rayFormula`
and `logExpansion`. The only condition on the original heights $H_P$ beyond
their domain and codomain is that $e^{-i\Lambda(H_P)}$ form a
[$(G,M)$-family](../../LinearAlgebra/GMFamilies.md). In particular the proof
allows differences of either sign across adjacent chambers.

## The regular limit

By `dense_weightRegular` the regular set is nonempty and its neighborhood
filter at zero is nontrivial. By `exists_tendsto_cM` the family sum has a
limit $L$ through this set, since it agrees there with a smooth extension.
These two results from [the regular limit proof](TwistedWeightLimitProof.md)
apply directly. The nontrivial filter identifies `twistedWeight`, defined by
`limUnder`, with $L$.

Suppose $H_P=z+G_P$ on the chambers. Apply `cM_heightFamily_shift` to
$G_P=-z+H_P$. The sum for $G$ is the sum for $H$ multiplied by
$e^{-i\Lambda(-z)}$, which tends to one. Thus `tendsto_remove_shift` gives
the same limit for $G$, without a separate family hypothesis on $G$.

Put $n=\dim(\mathfrak a_M\cap\mathfrak a_G^\perp)$. For each chamber $P$,
`chamberBasis` indexes a basis of this relative space by the simple roots
of $P$. The product in `theta` therefore has $n$ factors linear in $\Lambda$.
The inverse covolume is constant, so `theta_line` gives
$\theta_P(it\Lambda)=t^n\theta_P(i\Lambda)$.
For any regular $\Lambda$, all $t\Lambda$ with real $t\ne0$ are regular.
Restricting the preceding limit to this line gives

$$
  \lim_{t\to0,\ t\ne0}\sum_P \frac{e^{t c_P}d_P}{t^n}=L,
  \qquad c_P=-i\Lambda(G_P),\qquad d_P=\theta_P(i\Lambda)^{-1}.
$$

## Extracting the coefficient

`exp_sum_limit` works for any finite sum of this form. For fixed $t\ne0$ put

$$
  F_t(x)=\sum_P \frac{e^{x t c_P}d_P}{t^n},
  \qquad \Delta f(x)=f(x+1)-f(x).
$$

For every real $r>0$, substitution of $rt$ in the given limit yields
$F_t(r)\to Lr^n$. Induction on $k$ in `tendsto_diff` transfers this
convergence to $\Delta^k F_t(r)$ using only the values at $r$ and $r+1$
at each step. At $k=n$ and $r=1$ the arguments of the original sum are
$t,2t,\ldots,(n+1)t$, all nonzero. Mathlib's `fwdDiff_iter_eq_factorial`
now gives $\Delta^n F_t(1)\to L n!$.

On the other hand, each difference of $e^{xtc_P}$ introduces a factor
$e^{tc_P}-1$ by the exponential addition law (`diff_exp`). Thus

$$
  \Delta^n F_t(1)=\sum_P
    \left(\frac{e^{t c_P}-1}{t}\right)^n e^{t c_P} d_P
    \longrightarrow \sum_P c_P^n d_P.
$$

Here `exp_slope` restricts the complex derivative at zero to the real
line. Uniqueness of the limit and $n!\ne0$ give
$L=(n!)^{-1}\sum_P c_P^n d_P$, the claimed `ray` formula. For $n=0$
the zeroth difference is the identity and $0!=1$.

## Ordered logarithmic products

Fix one regular $\Lambda$ before choosing $x,H,z$. For
$G_P=\sum_\omega\log(x_\omega)Y_{P,\omega}$, linearity and
`Fintype.sum_pow` expand $c_P^n$ as a sum over maps
$j:\mathrm{Fin}\,n\to\Omega$. Separating each product in `log_power` and
interchanging the two finite sums gives the coefficient

$$
  C_j=\frac{1}{n!}\sum_P d_P
       \prod_{k\in\mathrm{Fin}\,n}\bigl(-i\Lambda(Y_{P,j(k)})\bigr)
$$

of $\prod_k\log(x_{j(k)})$. The latter is `logWeight` with every absolute
value flag false. Repetitions are allowed, and in rank zero the unique
empty tuple contributes an empty product of one. The coefficients work
for all specializations satisfying the hypotheses. The identity uses
Lean's `Real.log` and requires no positivity condition on its inputs.
