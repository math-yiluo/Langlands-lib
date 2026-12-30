# Partial normalization of real intertwining operators

`rationalNormalization` proves all four identities in
[`RationalNormalizationStatement`](RationalNormalization.md). They express the
partial normalization of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, IX.5.1, printed pp. 1062–1065
(`moeglin-waldspurger-2016-twisted-stabilization-2`). The root data and the
family \(J\) are given. The proof concerns their pointwise values, with Mathlib's
conventions that gamma takes the value zero at its poles and \(0^{-1}=0\).

## One real root

For \(s\ne 0\), `Complex.Gammaℝ_add_two` gives
\(\Gamma_{\mathbb R}(s+2)=\Gamma_{\mathbb R}(s)s/(2\pi)\).
`gammaZero_add_one` substitutes this into the definition of \(\Gamma_0\) to obtain
\[
\Gamma_0(s+1)
 = \frac{\Gamma_{\mathbb R}(s+1)}{\Gamma_{\mathbb R}(s+2)}
 = \frac{2\pi}{s}\frac{\Gamma_{\mathbb R}(s+1)}{\Gamma_{\mathbb R}(s)}
 = \frac{2\pi}{s}\Gamma_0(s)^{-1}.
\]
Lean expands division into multiplication by inverses, distributes inverses
across products and rearranges factors. No gamma value is cancelled, so the
calculation also applies at negative integers with the stated conventions.

`realRootFactor_eq` splits the bound \(N\le 1\) into two cases. For \(N=0\)
the factor is \(\Gamma_0(s)\). For \(N=1\) it is \(\Gamma_0(s+1)\), so the shift
formula gives \(\Gamma_0(s)^{-1}(2\pi/s)\). Thus in both cases
\[
r_\alpha=\rho_\alpha(2\pi/s)^N,\qquad
\rho_\alpha=\Gamma_0(s)^{(-1)^N}.
\]

## Cancelling the transcendental factor

Write \(s_\alpha=\texttt{D.realValue}\;\alpha\;l\) and
\(t_\beta=\texttt{D.complexValue}\;\beta\;l\). Suppose each \(s_\alpha\) avoids
all nonpositive integers. By `Complex.Gammaℝ_eq_zero_iff`, a zero of the
numerator of \(\Gamma_0(s)\) implies \(s=-2n\), and a zero of its denominator
implies \(s+1=-2n\), hence \(s=-(2n+1)\), for some \(n\in\mathbb N\).
`gammaZero_ne_zero` therefore applies at every \(s_\alpha\). Integer powers
preserve nonvanishing, so \(\rho=\prod_\alpha\rho_\alpha\ne 0\).

The same hypothesis excludes \(s_\alpha=0\). In `rationalFactor_eq`,
`Finset.prod_congr` applies the single-root identity at each \(s_\alpha\),
and `Finset.prod_mul_distrib` separates the product of the \(\rho_\alpha\).
Cancelling it gives
\[
r^{\mathrm{rat}}=\rho^{-1}r
 = \left(\prod_\beta \frac{2\pi}{t_\beta}\right)
   \prod_\alpha\left(\frac{2\pi}{s_\alpha}\right)^{N_\alpha}.
\]
The complex-orbit product is unchanged throughout. If some \(t_\beta=0\),
both sides have the totalized value zero.

## Rescaling the family

`partialNormalization_eq` assumes only \(r=\texttt{D.factor}\;l\ne 0\).
For any family with values in a complex vector space, `smul_smul` combines
the scalar actions and \(rr^{-1}=1\) gives
\[
r^{\mathrm{rat}}\mathbin{\bullet}R
 = (\rho^{-1}r)\mathbin{\bullet}(r^{-1}\mathbin{\bullet}J(l))
 = \rho^{-1}\mathbin{\bullet}J(l)=R^{\mathrm{rat}}.
\]
This step uses the definition of \(r^{\mathrm{rat}}\) directly. It needs no
assumption on \(\rho\). Rationality of matrix coefficients of intertwining
operators requires additional representation theory and lies outside these
identities.
