# Logarithmic discriminant weights on a maximal torus of GLₙ

Let \(F\) be a nonarchimedean local field and \(n>0\). Let \(T\) be a rational
maximal torus of \(\mathrm{GL}_n(F)\), the centralizer of a regular semisimple
element, with a Haar measure \(\mu\) for the Borel structure inherited from
\(\mathrm{GL}_n(F)\). Write \(D\) for `weylDiscriminant`, \(|\cdot|\) for
`LocalField.residueNormalizedAbsoluteValue F` and \(\sigma\) for `matrixHeight F n`,
Waldspurger's logarithmic height for the identity embedding.

`WeylTorusLogDiscriminantIntegrabilityStatement` says: for every \(N\in\mathbb N\)
there is \(d\in\mathbb N\) such that for every real \(s>d\) the function
\[
t\longmapsto \bigl(1+\bigl|\log|D(t)|\bigr|\bigr)^N\,(1+\sigma(t))^{-s}
\]
is integrable on the regular points `T.regularPoints` for \(\mu\). The theorem
`integrableOn_log_weylDiscriminant_mul_rpow_neg` proves it.

## Proof

The file extends \(|D|\) by zero off the regular semisimple set. The proof uses
Lean's values \(\log 0=0\) (`Real.log_zero`) and \(0^{-\delta}=0\) for \(\delta>0\)
(`Real.zero_rpow`). With them, the negative power and the logarithm of the
extension vanish at non-regular points, and the estimates below for the extension
hold at every point of \(T\), including those where it is zero. On regular
points `adjointEta_generalLinear_eq` gives \(\eta(g)=D(g)\det(g)^{n-1}\), where
\(\eta\) (`adjointEta`) is the coefficient of \(X^{n}\) in the characteristic
polynomial of \(\operatorname{ad}g\). A continuous function on matrices that is
homogeneous of degree \(k\) is bounded by a constant times the \(k\)-th power of
the largest absolute value of an entry. The proof rescales a matrix by a power of an element
\(\varpi\) with \(0<|\varpi|<1\) into a compact annulus. This bound for \(\eta\)
and \(\det\), applied to \(g\) and \(g^{-1}\), gives
\(|D(g)|\le C e^{a\sigma(g)}\) and
\(|D(g)|^{-\delta}\le|\eta(g)|^{-\delta}|\det g|^{\delta(n-1)}\).

*Local integrability on the Lie algebra.* Let \(L\) be `weylTorusLie γ`, the
commutant in \(M_n(F)\) of a regular semisimple \(\gamma\) with centralizer \(T\).
In the coordinates of a basis of \(L\), the restriction of \(\eta\) is the
homogeneous coefficient of `LinearMap.polyCharpoly`. It is nonzero because
\(\eta(\gamma)=D(\gamma)\det(\gamma)^{n-1}\ne0\). The residue-normalized absolute
value is a positive power of the local norm. So
`homogeneousPolynomialNegativePower` gives \(\delta>0\) such that
\(|\eta|^{-\delta}\) is integrable on the unit entry-norm ball of \(L\) for every
additive Haar measure.

*Translates.* For \(\tau\in T\) and \(R\ge0\), the integral of
\(|\eta(\tau(1+x))|^{-\delta}\) over the ball of radius \(R\) in \(L\) is at most
\(C e^{c\sigma(\tau)}\) times the unit-ball integral, where \(C\) and \(c\) do not
depend on \(\tau\). Choose \(m\) with \(|\varpi|^{-m}\) comparable to
\((1+R)e^{\sigma(\tau)}\). Left multiplication by \(\varpi^m\tau\) is a linear
automorphism \(S\) of \(L\), and \(S(1+x)\) lies in the unit ball. By homogeneity of
\(\eta\) the scalar \(\varpi^{-m}\) only decreases the negative power. Change of
variables along \(S\) multiplies by the inverse Haar modulus `distribHaarChar` of
\(\det S\). Since \(S^{-1}\) enlarges entry norms by at most \(|\varpi|^{-2m}\),
comparing balls bounds the modulus by \(|\varpi|^{-2m\dim L}\).

*Averages over a compact open subgroup.* Let \(U\subseteq T\) be a compact open
subgroup and \(h(u)=u-1\) the affine coordinate `T.affineCoordinate` from \(T\) to
\(L\). For an additive Haar measure \(\xi\) on \(L\),
`WeylTorus.exists_affineCoordinate_haar` gives \(c_0>0\) with
\(h_*(\mu|_U)=c_0\,\xi|_{h(U)}\), the restriction of \(\xi\) to the chart image
\(h(U)\). Since \(U\) is compact, \(\sigma\le B\) on \(U\) for some \(B\), so
\(h(U)\) lies in the ball of radius \(e^{B}+1\) in \(L\). For \(u\in U\) one has
\(\tau u=\tau(1+h(u))\), and the first paragraph bounds the negative power of the
extended discriminant at \(\tau u\) by a constant times
\(e^{c'\sigma(\tau)}|\eta(\tau(1+h(u)))|^{-\delta}\). Integrating over \(h(U)\),
enlarging \(h(U)\) to that ball and applying the translate step give
\(\int_U|D(\tau u)|^{-\delta}\,d\mu(u)\le C e^{c\sigma(\tau)}\) for all
\(\tau\in T\), with \(|D|\) the extension.

*Logarithmic moments.* An elementary real inequality states the following.
If \(L\ge1\) and \(0\le\Phi\le e^{AL}\), then
\((1+|\log\Phi|)^N\le K L^N\bigl(1+e^{-c(L-1)}\Phi^{-\delta}\bigr)\). At
\(\Phi=0\) the left side is \(1\) and the right side is \(KL^N\ge1\), by the
values above and because the proof takes \(K\ge1\). For small positive \(\Phi\) it uses \(x^N\le N!\,e^x\). Take \(L=1+\sigma(\tau)\) and
\(\Phi=|D(\tau u)|\le e^{AL}\). The factor \(e^{-c\sigma(\tau)}\) cancels the growth
of the previous bound, so
\(\int_U(1+|\log|D(\tau u)||)^N\,d\mu(u)\le K'(1+\sigma(\tau))^N\).

*Averaging.* Take for \(U\) the largest compact open subgroup given by
`regularCentralizer_hasLargestCompactOpenSubgroup`, so \(0<\mu(U)<\infty\). Since
\(T\) is commutative and \(\mu\) is invariant, Tonelli gives
\(\mu(U)\int_T\Phi\,d\mu=\int_T\int_U\Phi(tu)\,d\mu(u)\,d\mu(t)\) for the integrand
\(\Phi\). Submultiplicativity gives \(\sigma(t)\le\sigma(tu)+\sup_U\sigma\), so
\((1+\sigma(tu))^{-s}\le(1+\sup_U\sigma)^s(1+\sigma(t))^{-s}\). The inner integral is
therefore at most a constant times \((1+\sigma(t))^{-(s-N)}\). By
`exists_integrable_matrixHeight_rpow_neg` this is integrable when
\(s-N\) exceeds the volume degree \(D_T\) of \(T\), and the proof takes
\(d=D_T+N\). On regular points the extended discriminant is \(|D|\).

## Sources

The statement serves Clozel's deduction in *Invariant harmonic analysis on the
Schwartz space of a reductive p-adic group* (1991), Corollary 3 to Theorem 2,
printed p. 106 (PDF p. 117). That deduction integrates a bound on normalized
orbital integrals over the tori by the Weyl integration formula. With this
estimate, a bound with a factor \((1+|\log|D(t)||)^N\) can be integrated in the
same way as Clozel's uniform bound (Corollary 2, printed p. 106). The height is the
one in Waldspurger, *La formule de Plancherel pour les groupes p-adiques* (2003),
I.1, printed p. 242 (PDF p. 8). The steps above are derived for this file. They
combine the local integrability of negative powers of homogeneous polynomials
with Haar measure on the torus.
