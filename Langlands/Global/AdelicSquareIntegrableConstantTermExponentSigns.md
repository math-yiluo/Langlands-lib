# Signs of exponents of square-integrable inducing forms

`SquareIntegrableConstantTermExponentSignsStatement` is the strict
sign condition for proper constant terms of a square-integrable
inducing form. Let \(P_I=M_IU_I\) be the inducing parabolic and let
\(P_{I_1}\) be a proper standard parabolic contained in it. The
statement takes a finite automorphic exponent decomposition of the
actual constant term along \(U_{I_1}\). Its labels \(\mu\) use the
normalization of `HasExponent`, so the raw character of the
component has parameter \(\mu+\rho_{I_1}\).

For a nonzero component the real part of \(\mu\), restricted to the
split component of \(P_{I_1}\), is a combination of the restricted
simple roots from \(I\setminus I_1\) with strictly negative
coefficients. `OmittedLeviSimpleRoot I I₁` indexes these roots.
`HasNegativeRelativeExponentCoefficients` expresses equality after
restricting both the real torus character and the root combination
to the same split component. These are the simple-root directions
of the inner parabolic in \(M_I\). The positivity convention is that
the simple-root logarithms are nonnegative on the standard chamber.

Lapid defines \(E_R(\varphi)\) using the normalized exponents of
constant terms for \(R\subset P\). The proof of Lemma 6 writes
the real part of \(\mu\in E_{P_w}(\varphi)\) in precisely these
relative simple-root coordinates, before applying the Weyl element
\(w\). For a nested pair \(P_{I_1}\subset P_I\), the identity
representative with target \(P_{I_1}\) has source intersection
\(P_{I_1}\). The cited square-integrability argument of
Mœglin–Waldspurger I.4.11 is applied on the inducing Levi, with
the normalizations of its slices from I.2.17. The statement
isolates the sign input before Weyl transport. It takes the
ambient exponent decomposition as data.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, Clay Math. Proc. 13 (2011), §4, pp. 315–316,
  and §6, (13) and the start of the proof of Lemma 6, pp. 322–323.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein
  Series*, Cambridge University Press, 1995, I.2.17, pp. 37–38,
  and I.4.11, pp. 74–77.
