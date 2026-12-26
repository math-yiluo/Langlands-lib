# Finite differences for contour shifts

`shiftedCoefficient` proves `ShiftedCoefficientStatement`. The statement
formalizes the contour integral of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VIII.1.3, printed p. 938 (PDF p. 378),
and the analytic part of the finiteness argument for the sum (1) on
pp. 939–941 (PDF pp. 379–381). The poles have the binomial form
$e^{\langle\lambda,\check\alpha\rangle}=c$ of VIII.1.2, p. 936, and the torus
carries the measure of total mass one fixed there. The source is
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## Route compared with the source

Mœglin and Waldspurger assert independence of the point $\nu_{\tilde S}$
(p. 938); in the descent argument they move the contour along an explicit
segment free of polar hyperplanes (opening paragraph of p. 940).
For finiteness they let $\nu_{\tilde S}$ tend to infinity inside the dual
chamber and use an exponential growth bound for the rational function
(pp. 940–941). The Lean proof uses no contour deformation and no growth
bound. It only uses Fourier coefficients on one contour at a time. Each
binomial factor $z^a-c$ gives an exact recurrence between the coefficients
of $f$ and those of $f\cdot(z^a-c)$. The inequalities of `DeepShift`
make the iterated recurrence decay geometrically. Induction on the list of
factors reduces both assertions to Laurent polynomials, for which the
coefficients are explicit.

## Laurent polynomials and regular contours

Write $A_\nu(f,x)$ for the integral of $f(z)z^{-x}$ on the torus shifted by
$\nu$. By `contour_monomial`, the monomial $z^a$ there equals
$\exp(\nu(a))$ times the character `phase a`. By `contour_norm` its
absolute value is $\exp(\nu(a))$, so `DeepShift.nonzero` shows that an
admissible shift avoids all zeros of the denominator. The character
integral `integral_phase` gives `shifted_monomial`: $A_\nu(z^a,x)=1$ for
$a=x$ and zero otherwise. Monomials contain one and are closed under
products, so their linear span is the whole algebra `regular Λ`. Induction
on the span gives continuity along the contour, independence of shift and
finiteness of support in every upper half-space for Laurent polynomials.
At the addition step, continuity on the compact torus supplies the
integrability needed for linearity.

## Removing a factor

Suppose $w(a)>0$ and $|c|<\exp(\nu(a))$ for both shifts. Put
$g(z)=f(z)(z^a-c)$. The integral identity
$$
 A_\nu(g,x+a)=A_\nu(f,x)-c A_\nu(f,x+a)
$$
follows by multiplying out the integrand. On each contour the function
$f$ is continuous, as the quotient of a Laurent polynomial by the
nonvanishing denominator. A bound $C$ for $|f|$ there gives
$|A_\nu(f,y)|\le C\exp(-\nu(y))$. Therefore
$$
 |c^n A_\nu(f,x+na)|
 \le (|c|/\exp(\nu(a)))^n C\exp(-\nu(x)) \longrightarrow 0.
$$
If the two shifts give the same coefficients for $g$, their difference
$D$ for $f$ satisfies $D(x)=cD(x+a)$, hence $D(x)=c^nD(x+na)$ for all
$n$. The limit above shows that $D$ vanishes. The same argument at a
single shift shows that $A_\nu(f,x)\ne0$ implies $A_\nu(g,x+na)\ne0$ for
some $n\ge0$. For $w(x)\ge b$, every such $y=x+na$ satisfies
$w(y)\ge b$, so it lies in the finite support of the coefficients of $g$
above $b$. For each such $y$ only finitely many $n$ are possible, since
$n\le (w(y)-b)/w(a)$.

The induction on the list of factors maintains the numerator identities
$f\cdot\prod(z^a-c)=g$ on both contours, with $g$ a Laurent polynomial. If
$w(a)<0$ and $\exp(\nu(a))<|c|$, the identity
$$
 z^{-a}-c^{-1}=-c^{-1} z^{-a}(z^a-c)
$$
replaces the factor by one with exponent $-a$ and constant $c^{-1}$, which
satisfies $w(-a)>0$ and $|c^{-1}|<\exp(\nu(-a))$, at the cost of the
Laurent monomial $-c^{-1}z^{-a}$ in the numerator. If $c=0$,
multiplication of the numerator by $z^{-a}$ removes the factor directly.
These operations allow repeated factors and use the numerator identity only
on the two contours, so no value at the polar locus is constrained.

## Assembly

The first assertion of the statement is `DeepShift.nonzero`. For the
second, the hypothesis $f\cdot\prod(z^a-c)=g$ off the zeros of the
denominator holds in particular on both contours, so the induction applies
and gives `Controlled`.

For the affine assertion, write $C_x(z)$ for `coefficient φ x z`; then
$C_x(z)=C_y(z)\,z^{-(x-y)}$. Thus the
integral of `coefficient φ x` on the contour equals $A_\nu$ of
`coefficient φ y` at $x-y$. The numerator in `ClearsAt φ y` gives the
second assertion for `coefficient φ y`. Its independence of shift transfers
directly. Its finite support above $b-w(y)$, translated by $y$, contains
the support of the affine integrals above $b$.
