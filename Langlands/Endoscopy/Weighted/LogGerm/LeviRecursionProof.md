# Power savings and finite descent for logarithmic germs

`Langlands.Endoscopy.Weighted.LogGerm.logarithmicDescent` proves
[`LogarithmicDescentStatement`](LeviRecursion.md). Given the descent rows,
the proof constructs an expansion of each shifted function with its prescribed
unshifted value as constant. The number of roots in the row bounds the number
of substitutions needed.

The motivation is C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), II.3.1, pp. 276–277, especially (1), and
II.4.7(1)–(2), p. 307 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
II.3.1 defines the admissible domains and asserts stability of power-saving
errors under logarithmic products. II.4.7 obtains the ordinary constant from
an expansion in distribution-valued coefficients. The argument here derives
the constant directly from the scalar hypotheses of `LeviRecursionStatement`.
Realizing the rows for a group and proving uniqueness of the constant are
separate questions.

## One logarithm and the error bound

Write $N$ for `residueNormalizedAbsoluteValue F` and fix a domain parameter
$t>0$. For a root $\alpha\in S$ put $x=\alpha(a)$ and $y=N(x-x^{-1})$.
By continuity of character evaluation, inversion near one and
`Plancherel.continuous_residueNormalizedAbsoluteValue`, we have $y\to 0$
and $N(1+x^{-1})\to N(2)>0$. The last inequality uses characteristic zero.
Using $x-x^{-1}=(x-1)(1+x^{-1})$ and $N(x-1)>t d(a)$, `root_bounds` obtains
$$
 K d(a)<y\le 1,\qquad K=t N(2)/2>0
$$
on the domain sufficiently near one.

Let $p=r/2>0$. Mathlib's `Real.abs_log_mul_self_rpow_lt` gives
$|\log y| y^p<1/p$. Since $K^p d(a)^p\le y^p$, the bound
$\|f(a)\|\le C d(a)^r$ implies
$$
 |\log y|\,\|f(a)\|\le \frac{C}{pK^p}d(a)^p.
$$
`logError` splits $d(a)^r$ into two factors $d(a)^p$ using nonnegativity.
This also works at radius zero, where the original bound forces $f(a)=0$.
The bound and neighborhood may depend on $t$, while $p$ is common to all
domains.

## Products and linearity

For permitted root families in $P,Q\subseteq S$, `products_mul` uses
`linearIndependent_sum` on their disjoint union. The two spans of the
families lie in the respective disjoint character spans. Reindexing by
`finSumFinEquiv` gives a permitted family of length $n+m$, whose monomial
is the pointwise product by `Fintype.prod_sum_type`. The length is positive.
`disjointProduct` extends this calculation to both complex spans by
`Submodule.span_induction₂`.

`Equivalent.add` intersects the neighborhoods for two errors with the one
where $d(a)<1$, takes the smaller positive exponent and adds the bounds.
`Equivalent.smul` multiplies the bound by $\|z\|+1$, keeping it positive at
$z=0$. For `expansionLinear`, the zero representative gives constant zero.
Adding or scaling representatives combines their positive parts inside the
same submodule, and the generic equalities give the claimed sum or multiple
of the constants. The error estimates apply to the resulting representatives.
`Equivalent.mul_of_mem` iterates `logError` over a finite product of
one-factor monomials and then uses span induction to allow any multiplier
in `positiveSpan F S`.

## Descent by root count

Write $S_H$ for a row's roots and $P_H(v)$ for its correction. For every
term $L$ and partner $R$, a nonzero integral root of $S_L$ belongs to $S_H$.
If it belonged to $S_R$, its real image would be in both disjoint spans and
would vanish. Injectivity of the integer cast in each coordinate gives a
contradiction. Thus `LeviDiagram.card_partner_lt` gives $|S_R|<|S_H|$.

`leviRecursion` proves simultaneously for all rows with $|S_H|\le n$ that
$u_H^n-c_H$ belongs to the positive span for $S_H$ and $f_H\simeq u_H^n$.
At $n=0$ there can be no term $L$, so the correction vanishes and the row
hypothesis gives the assertion for $u_H^0=c_H$.

At the successor step the induction hypothesis applies to every partner.
`correction_eq_sum` expresses the correction as a double sum of scalar
multiples of $b_L v_R$. Two computations then suffice.

* `correction_mem` splits $b_L u_R^n$ into $b_L(u_R^n-c_R)$ and $c_R b_L$.
  The first belongs to the positive span for $S_H$ by `disjointProduct`,
  the second by `positiveSpan_mono`. Taking the negative correction gives
  $u_H^{n+1}-c_H$ in that span.
* `correction_congr` uses the common roots $S$ for the errors. Each $b_L$
  belongs to the positive span for $S$, so multiplication, scaling and
  finite summation give $P_H(f)\simeq P_H(u^n)$. Adding this error to
  $c_H-(f_H+P_H(f))$ gives $(c_H-P_H(u^n))-f_H$. Symmetry now yields
  $f_H\simeq u_H^{n+1}$ in `solve_row`.

Finally, the inclusion $S_H\subseteq S$ puts $u_H^n-c_H$ in the common
positive span. The pointwise identity $u_H^n=c_H+(u_H^n-c_H)$ supplies the
generic equality in `HasConstantTerm`, so $u_H^n$ itself witnesses `Expansion`.
