# Periods and change of origin on the affine height torus

`Langlands.Stabilization.Local.Spectral.affineRational` proves both parts of
[`AffineRationalStatement`](AffineRational.md). The source is C. Mœglin and
J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.2, printed pp. 936–938 (PDF pp. 376–378), especially (1)–(5) and the
section formula immediately before VIII.1.3. The source identifier is
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## Periods and the section

Choose an affine lattice point as origin. The coordinate calculations work
for any additive subgroup $\Lambda$ of a real vector space. Evaluating the
real affine period condition $\mu(a)+c\in 2\pi\mathbb Z$ at $a=0$ gives
$c\in 2\pi\mathbb Z$. Subtracting this value gives the linear period
condition on $\mu$, and addition proves the converse. In particular, for
a linear period $\mu$ and $x\in\Lambda$, the lift $(\mu,-\mu(x))$ is an
affine period.

Write $t(a)=\exp(l(a))$ for the coordinates of `point Λ l`. Two such
points coincide exactly when their coordinates agree for each $a$.
`Complex.exp_eq_one_iff` applied to the exponential of the difference
identifies this fibre condition with $l(a)-m(a)\in 2\pi i\mathbb Z$ for
every $a\in\Lambda$. The same argument for constants gives the fibres of
`scalar`. In the splitting of (1) at $x$, the lift has constant term
$-l(x)$. Its exponential is $t(x)^{-1}$ for every representative $l$ of
$t$, which proves `sectionAt_point`.

## Descent and denominators

For $p=(t,z)$ write $S_x(p)=\varphi(p)/(z\,t(x))$ for `stripped φ x p`.
Since $z$ and all the exponential coordinates are nonzero, `stripped_change`
gives
\[
  S_y(p)=S_x(p)\,t(x-y),\qquad t(x-y)=t(x)/t(y).
\]
The multiplier is constant on each projection fibre. This preserves
condition (2) on any domain, in both directions by exchanging $x$ and $y$.
Under descent on the full domain, compare $(t,1)$ with the section
$(t,t(x)^{-1})$ in the same fibre. The divisor on the section is one, so
`coefficient φ x t` equals $\varphi(t,t(x)^{-1})$. This uses the section
formula on p. 938 with the splitting point chosen to be $x$.

Taking $z=1$ proves the same change formula for the coefficient $C_x(t)$.
By `monomial_regular`, both $t\mapsto t(x-y)$ and its inverse belong to the
algebra `regular Λ`. Closure under multiplication proves invariance of
polynomiality (3). For any nonzero regular denominator $d$ and regular
numerator $f$ with $C_x(t)d(t)=f(t)$ wherever $d(t)\ne0$, we have
\[
  C_y(t)d(t)=f(t)\,t(x-y) \qquad (d(t)\ne0).
\]
The new numerator is regular. Swapping $x$ and $y$ proves the converse for
the very same $d$, without evaluating a fraction at a pole. Quantifying over
$d$ proves (4). For (5) the proof retains the entire list of factors
$t(\check\alpha_j)-c_j$, including repetitions, so the witnesses for the
allowed coroot rays also remain unchanged.
