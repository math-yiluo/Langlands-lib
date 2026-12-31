# Product, first derivative and face limits of the real normalizing family

`rhoFamily` proves [`RhoFamilyStatement`](RhoFamily.md). The scalar factors
come from C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, IX.5.1, p. 1063 and IX.5.4, pp. 1067–1070
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The proof first computes the contribution of one root. The face limits then
follow from the first derivatives in the projected root coordinates of
[`OutsideRootFactors`](../../../TraceFormula/Ordinary/OutsideRootFactors.md).

## Regrouping the chamber factors

Let \(T\) index the real roots positive for the fixed parabolic, and let
\(S\) record the positive roots of the varying chamber. Write
\(x_e=x(e)\), \(\epsilon_e=(-1)^{N(e)}\),
\(r_e(z)=\Gamma_0(z)^{\epsilon_e}\) and
\(s_e=i\Lambda(\operatorname{pr}_a\check e)\).
Both `rhoForward` and `rhoBackward` use the index set \(T\setminus S\).
The latter takes the opposite root into account by negating the argument
of \(r_e\), with the same exponent.

In `rhoChambers_eq_prod`, distributing inverses and combining products in
IX.5.4 (2) puts the four contributions of each \(e\) together. Evaluation
of \(2^{-1}\Lambda\) gives the half shifts. Interchanging the two inverse
factors gives the expression on p. 1069,
\[
 c_e(s)=r_e(-x_e)\,r_e(x_e+s/2)^{-1}\,r_e(-x_e-s/2)^{-1}\,r_e(x_e+s).
\]
`Finset.prod_filter` thus gives the product over \(T\) of \(1\) for
\(e\in S\) and \(c_e(s_e)\) otherwise. This calculation uses no cancellation.
It holds for arbitrary finite \(T,S\), including arguments where Lean assigns
zero to the gamma function at a pole or to the inverse of zero.

## Differentiating the correction

Write \(\psi=\Gamma'/\Gamma\) and put
\[
 \psi_0(z)=\tfrac12\bigl(\psi(z/2)-\psi((z+1)/2)\bigr).
\]
For \(z\) outside the nonpositive integers, \(z+1\), \(z/2\) and
\((z+1)/2\) also avoid them. Mathlib's differentiability and nonvanishing
results for \(\Gamma\) give \(\Gamma'(w)=\Gamma(w)\psi(w)\) at the two
half arguments. The product rule for
\(\Gamma_{\mathbb R}(z)=\pi^{-z/2}\Gamma(z/2)\) now gives
\[
 \Gamma_{\mathbb R}'(z)=\Gamma_{\mathbb R}(z)
   \frac{\psi(z/2)-\log\pi}{2}.
\]
By [`gammaZero_ne_zero`](RationalNormalizationProof.md) the quotient
\(\Gamma_0(z)=\Gamma_{\mathbb R}(z)/\Gamma_{\mathbb R}(z+1)\) is nonzero,
so its denominator is nonzero as well. The quotient rule cancels the two
\(\log\pi\) terms, giving \(\Gamma_0'(z)=\Gamma_0(z)\psi_0(z)\).
`hasDerivAt_realRootRho` applies the integer power rule to conclude that
\(r_e(z)\ne0\) and \(r_e'(z)=r_e(z)\epsilon_e\psi_0(z)\).

For \(x=x_e\notin\mathbb Z\) these formulas hold at both \(x\) and
\(-x\). In `rhoCorrection_spec` the four values at \(s=0\) cancel in
pairs, giving \(c_e(0)=1\). The first factor is constant. The two inverse
factors have inner derivatives \(1/2\) and \(-1/2\), respectively, and
inversion contributes a minus sign to each logarithmic derivative. The
last factor has inner derivative one. Thus the product rule gives
\[
 c_e'(0)=\epsilon_e\left(-\tfrac12\psi_0(x)
       +\tfrac12\psi_0(-x)+\psi_0(x)\right)
   =\epsilon_e\,\Gamma_1(x).
\]
The last equality uses `gammaOne_eq`, which expands the four digamma terms
on p. 1070 to identify \(\Gamma_1(x)=(\psi_0(x)+\psi_0(-x))/2\).

## Face limits in wall coordinates

Assume `IsRootSet R`, `IsLeviSpace R a` and, for each \(e\in T\),
\(e\in R\), \(\operatorname{pr}_a e\ne0\) and \(x_e\notin\mathbb Z\).
Put \(d_e=2/\langle e,e\rangle\) and \(t_e=\Lambda(\operatorname{pr}_a e)\).
Linearity of the projection and of \(\Lambda\) gives \(s_e=i d_e t_e\).
Consequently `rhoChambers` is `rootProduct` with
\[
 f_e(t)=1,\qquad g_e(t)=c_e(i d_e t).
\]
Both take value one at zero. The proof composes the complex derivative
with multiplication by \(i d_e\), then uses `HasDerivAt.comp_ofReal` to
restrict the argument to the real line. This verifies `Normalized` and gives
\[
 D_e=g'_e(0)-f'_e(0)=i d_e\,\epsilon_e\Gamma_1(x_e).
\]

For \(L\in\texttt{leviSpaces R a}\), let \(R_L=\texttt{subsystem R L}\)
be the roots of \(R\) vanishing on \(L\). The face sum `cQM` at every
regular point of \(L\) has the limit `rootLimits` as the parameter tends
to zero off the walls, by `rootProduct_limits`. Substituting \(D_e\) in
`derivativeSum` for each \(J\subseteq T\cap R_L\) identifies that limit
with `rhoLeviValue`,
\[
 \sum_{J\subseteq T\cap R_L}\left(\prod_{e\in J}D_e\right)
   \operatorname{coefficient}(R_L,a,\operatorname{wallProduct}(a,J)).
\]
Here `wallProduct` multiplies \(t_e\) for \(e\notin S\) and zero for
\(e\in S\) over \(e\in J\). `rootLimits_self` gives value one at \(L=a\).
For the full chamber sum, `coefficient_rootProduct` gives the same expansion
with \(R\) in place of \(R_L\) and all \(J\subseteq T\).

This leaves the wall coefficients in the Library's convention. In the
[rank-one calculation](RhoFamily.md#the-expansion-and-mws-formula-4), the
factor \(c_e\) occurs on the chamber with denominator \(-i t_e/\|e\|\),
so the limit is \(-\|\check e\|c_e'(0)\). MW's printed (4) has the
opposite sign in that example. The theorem makes no identification with
that volume formula.
