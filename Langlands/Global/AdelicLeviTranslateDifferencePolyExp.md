# The polynomial-exponential difference on a lower Levi quotient

The module `Langlands.Global.AdelicLeviTranslateDifferencePolyExp` defines the
fixed-displacement kernel with a right-translation correction on the norm-one Levi
\(M_Q(\mathbb A)^1\). It shows that, after integration over a lower quotient, the
difference between the translated and the untranslated kernel is a polynomial
exponential in the displacement with no zero exponent.

Throughout, \(G\) is connected reductive over a number field \(F\) with a maximal split
torus, a generic cocharacter \(\nu\), relative root reflection data \(D\), a compact
subgroup \(K\) in good position for the minimal parabolic and a bijective real-linear
restriction \(X_F(P_0)\otimes\mathbb R\to X_F(T)\otimes\mathbb R\). Let \(R\subseteq Q\)
be sets of simple roots with \(Q_R\le Q_Q\), \(\iota_Q\) the Levi inclusion,
\(\Gamma_R^1\) the rational norm-one parabolic subgroup of the lower parabolic of
\(M_Q\) indexed by \(R\), and \(\mu_R\) the Haar quotient measure on
\(\Gamma_R^1\backslash M_Q(\mathbb A)^1\). Write \(H_0\) for the height and
\(\Gamma_R'^Q\) for `gammaPrime`.

## Definition

`relativeLeviGammaTranslateKernel R Q Tp φ ψ k s X` is the function on
\(M_Q(\mathbb A)^1\)
\[
  w\mapsto\Lambda^{T,R}\varphi(yk)\,
    \Gamma_R'^Q\bigl(H_0(y)-T,\;X-(H_0(y\,\iota_Q(s))-H_0(y))\bigr)\,
    \overline{\psi(yk)},\qquad y=\iota_Q(w),
\]
for \(k\in K\) and \(s\in M_Q(\mathbb A)\). The middle factor is the Library's
`rightTranslateGammaPrime` with parameters \(T\) and \(T+X\).

## Statements

`relativeLeviGammaTranslateKernel_one`. At \(s=1\) the kernel is
\(\Lambda^{T,R}\varphi(\iota_Q(w)k)\,\Gamma_R'^Q(H_0(\iota_Q(w)k)-T,X)\,
\overline{\psi(\iota_Q(w)k)}\).

`relativeLeviGammaTranslateKernel_measurable_invariant`. If \(Q\) is simple,
\(R\subseteq Q\), and \(\varphi,\psi\) are continuous and left invariant under
\(U_Q(\mathbb A)M_Q(F)\), then the kernel is measurable and left invariant under
\(\Gamma_R^1\).

`properRelativeGammaExponents_finite`. For finite label families the set
`properRelativeGammaExponents` is finite.

`relativeLeviGammaTranslateDifference_isPolyExpWithin`. Let \(Q\) be simple,
\(R\subseteq Q\), and let \(\lambda_j\) (\(j<k\)), \(\lambda'_{j'}\) (\(j'<k'\)) be complex
character parameters of \(P_R\) satisfying `HasRegularRelativePairLabels` relative to
\(Q\). Fix \(n\). There is \(d\) with the following property. Let \(T\) be a truncation
parameter and \(\varphi,\psi\) continuous and left invariant under \(U_Q(\mathbb A)M_Q(F)\),
with \(\varphi_{Q_R}=\sum_jf_j\) and \(\psi_{Q_R}=\sum_{j'}f'_{j'}\) for functions with
`HasPolynomialOrbit` for their labels and degree \(n\). Let \(g\in K\), and assume that the
kernel at \(g\), \(s=1\) and \(X\) is \(\mu_R\)-integrable for every \(X\). Then for every
\(s\in M_Q(\mathbb A)\)
\[
  X\mapsto\int_{\Gamma_R^1\backslash M_Q(\mathbb A)^1}\text{kernel}(g,s,X)
    -\int_{\Gamma_R^1\backslash M_Q(\mathbb A)^1}\text{kernel}(g,1,X)
\]
lies in `IsPolyExpWithin` for `properRelativeGammaExponents` and the bound \(d\). The
bound depends only on \(R\), \(Q\), the labels and \(n\).

## Proof

`relativeLeviGammaTranslateKernel_one` uses the right \(K\)-invariance of the height.
Measurability and invariance follow from the rational invariance of relative truncation
and of the height cutoff.

For the difference, write the quotient integral in the shell coordinates of the lower
parabolic of \(M_Q\): radical \(n\), split point \(a\), lower norm-one Levi \(m\) and
compact \(k'\) (`integral_parabolicQuotient_eq_shellCoordinates`,
`integral_eq_integral_shellReorder`). At a shell point the translated kernel is the
untranslated kernel with displacement \(X-(H_0(\iota_Q(k's))-H_0(\iota_Q(k')))\), which
depends only on the compact coordinate (a private lemma based on
`rightTranslateGammaPrime_intrinsicParabolic_mul`). Integrability of the translated
kernel follows from `integrable_mul_rightTranslateGammaPrime_of_fixed`. The radical
integral replaces \(\psi\) by its constant term (`integral_shellRadical_gammaTerm`), and the
split integral is `relativeGammaSplitIntegral` (`integral_shellSplit_eq`). For fixed
remaining coordinates, `relativeGammaSplitIntegral_sub_translate` makes the difference of
split integrals a polynomial exponential with proper exponents and bound
\(kk'(m+m)\), \(m=(2^{|Q\setminus R|}-1)(2n+1)\). Integrating over the remaining
coordinates stays in the same finite-dimensional space
(`polynomialExponentialParameterIntegral`). The proof takes \(d=|S|(kk'(m+m)+1)\) for
the finite exponent set \(S\).

## Provenance

This is the lower-quotient calculation in the right-translation argument of
[M. Zydor, *Periods of automorphic forms over reductive subgroups*, arXiv:1903.01697v2,
Theorem 4.1(4), p. 33](https://arxiv.org/pdf/1903.01697v2#page=33). The two-height
expansion of the cutoff is the identity of [H. Jacquet, E. Lapid and J. Rogawski,
*Periods of automorphic forms*, J. Amer. Math. Soc. 12 (1999), §7, equation (26),
p. 194](https://www.math.columbia.edu/~hj/S0894-0347-99-00279-9.pdf#page=22).
