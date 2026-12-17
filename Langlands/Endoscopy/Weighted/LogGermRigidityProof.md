# Rigidity of logarithmic germs on a split torus

`Langlands.Endoscopy.Weighted.LogGerm.logGermRigidity` proves
[`LogGermRigidityStatement`](LogGermRigidity.md). Write $p$ for the residue
characteristic of the characteristic-zero local field $F$ and $|\cdot|$
for its residue-normalized absolute value. Both arguments restrict the
[logarithmic products](LogGerm.md) to sequences tending to one. The radial
sequence recovers a representative at its starting point. The root arc
makes the constant coefficient of every positive-length product vanish.

## Powers near one

The residue-normalized metric induces the given topology, so a sequence
tends to $x$ exactly when its distances $|x_k-x|$ tend to zero. The strong
triangle inequality makes the absolute value locally constant at each
nonzero point. For a fixed positive integer $m$ the geometric sum
$1+x+\cdots+x^{m-1}$ tends to $m\ne0$ as $x\to1$. Thus near one

\[
  |x^m-1|=|m|\,|x-1|,\qquad |x-x^{-1}|=|2|\,|x-1|.
\]

The second identity follows from the first with $m=2$ and $|x|=1$.
The power formula also holds for negative exponents since inversion
preserves the distance to one for elements of absolute value one.
The exponent zero gives zero on both sides.

## Radial uniqueness

`radialUniqueness` first verifies that $R(a)=\sum_i |a_i-1|$ is
nonnegative and tends to zero at the identity, by finite summation.
Take a ball about one where both scalar identities hold for $m=p$ and
$m=2$. Since $0<|p|<1$, raising to the $p$-th power preserves this ball
and scales distance to one by $|p|$. By continuity and finiteness, for
all $a$ sufficiently near one the coordinates and the listed character
values lie in this ball. For $a_k=a^{p^k}$ we get $a_k\to1$ and

\[
  R(a_k)=|p|^k R(a),\qquad
  |\alpha(a_k)-1|=|p|^k |\alpha(a)-1|.
\]

Fix such an $a$ in general position. For each listed character the
logarithm $L_\alpha(a)=\log|\alpha(a)-\alpha(a)^{-1}|$ satisfies
$L_\alpha(a_k)=L_\alpha(a)+k\log|p|$. The factor $|2|$ is present at
both points and this works also at $p=2$.

Suppose $d\le B R$ near one. Choose $c>0$ small enough that
$c B R(a)<|\alpha(a)-1|$ for every listed character. This finite set of
strict inequalities holds for all sufficiently small positive $c$, even
when the list is empty. Scaling shows that $a_k$ eventually lies in
`domain S d c`. Thus the bound $\|u(a_k)\|\le C d(a_k)^r$ for $r>0$
forces $\|u(a_k)\|\to0$. Both $C$ and the neighborhood for the bound
may depend on the chosen $c$.

Take a representative $v$ of $u$ in `logSpan` and choose $a$ close
enough for $u(a)=v(a)$ in general position. The affine formulas give a
complex polynomial $P$ with $P(0)=v(a)$ and $P(k)=v(a_k)$ eventually.
In `restrict_product` the polynomial is the product of the affine
factors. `restrict_span` extends this construction by linear induction,
tracking the value at zero by the linear functional of evaluation at $a$.
It includes the constant generator $1$. Since $a_k$ is eventually generic,
$\|P(k)\|\to0$. If $P$ had positive degree, `Polynomial.tendsto_norm_atTop`
would give $\|P(k)\|\to\infty$. In degree at most zero uniqueness of the
limit gives $P(0)=0$. Hence $u(a)=0$ as required.

## The root arc

Assume $p>5$ and take the rationally independent directions $\Delta_j$
of `SmallRootCoordinates`. In `integral_dual` the coordinate map on their
rational span extends linearly to $\mathbb Q^I$. Clearing the finitely many
matrix entries with a common nonzero integer $D$ gives integral rows $w_j$
such that for $\alpha=\sum_j c_j\Delta_j$,
$\sum_i w_j(i)\alpha(i)=D c_j$. The sign of $D$ is immaterial.

For $t=p^k$ and indices beginning at zero, `rootArc` uses

\[
  b_j(k)=1+t^{j+1}/D,\qquad a_k(i)=\prod_j b_j(k)^{w_j(i)}.
\]

If a scalar is zero, `arc_factor` replaces it by one. This affects only
finitely many indices since each scalar tends to one. The points $a_k$
therefore tend to one. By `eval_dual`,
$\alpha(a_k)=\prod_j b_j(k)^{D c_j}$. Every nonzero $c_j$ has ordinary
absolute value at most six, so $p\ge7$ gives $|c_j|=1$. The integer
power formula gives, eventually for each such $j$,

\[
  |b_j(k)^{D c_j}-1|=|D c_j|\,|t|^{j+1}/|D|=|t|^{j+1}.
\]

This calculation permits $p\mid D$. Let $i$ be the least index with
$c_i\ne0$. For large $k$ the distance $T=|t|^{i+1}$ is strictly between
zero and one. All the other factors have distance strictly less than $T$.
Their product does too, by induction using
$xy-1=x(y-1)+(x-1)$ and the strong triangle inequality. The same identity
with the leading factor gives $|\alpha(a_k)-1|=T$ since the summands have
distinct absolute values. Thus $\alpha(a_k)\ne1$ and, since $|2|=1$,

\[
   L_\alpha(a_k)=(i+1)\log|p|\,k.
\]

Finiteness gives a single tail for all characters. The least index is
chosen only for a member of the root set, so the construction includes
the empty set.

## Separation of constants

`constantSeparation` applies `restrict_product` and `restrict_span` to this
arc with the zero linear functional. Every product of positive length
restricts to a polynomial with value zero at zero, as every factor has
zero intercept. Consequently each $v$ in `positiveSpan` agrees eventually
on the arc with a polynomial $P$ satisfying $P(0)=0$. If $v$ agrees
generically near one with a constant $c$, then $c-P(k)=0$ eventually.
Applying the same polynomial limit argument to $c-P$ gives $c=P(0)=0$.
This uses no independence of the products as germs.
