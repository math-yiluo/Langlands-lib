# Integration at a simple polynomial root

Let \(\ell\) be prime and let \(k\) be a field of prime characteristic
different from \(\ell\). All schemes are objects over \(\operatorname{Spec} k\)
that are separated and of finite type over \(k\). \(D(X)\) is the bounded
constructible category of weil-conjectures with \(\overline{\mathbf Q}_{\ell}\)
coefficients, represented by `Profinite.padicAlgClRingObj ℓ`. The section
`polynomialZeroSection f` on \(Z(f) = \operatorname{Spec} k[X]/(f)\) and the integral
`polynomialZeroIntegral` are those of the module `PolynomialSupportSection`.

## Root points

For \(f \in k[X]\) and a root \(a \in k\) of \(f\),
`polynomialRootPointComponentOver f a h` is the rational point of \(Z(f)\) at
\(a\), as a morphism over \(k\). Its underlying morphism is a closed immersion.
For \(f = (X - a) G\) with \(G(a) \neq 0\), it is also an open immersion, by
the module `PolynomialRootComponent`.

## The local term at a simple root

`polynomialRootPointLocalTerm_mul`: let \(a \in k\) and \(G \in k[X]\) with
\(G(a)\) a unit. The local term `BorelMooreSection.localTerm` of
`polynomialZeroSection ((X - a) G)` at the root point \(a\) equals the integral for
\(X\).

The proof uses the deformation `rootDeformationPolynomial` of the module
`PolynomialRootComponent`,
\[
  (X - a)\bigl((1 - \lambda) + \lambda G(X)\bigr),
\]
over the localization of \(k[\lambda]\) at \(1 - \lambda + \lambda G(a)\). On
this parameter scheme the root \(a\) gives an open and closed component of the
zero scheme. That component maps isomorphically to the parameter scheme, so
it is proper over it. The parameter scheme is preconnected, because its
coordinate ring is a localization of \(k[\lambda]\) at a nonzero polynomial.
The proof takes the following steps.

1. Restrict `polynomialFamilyRelativeClass` to this component with
   `restrictRelativeClass` (module `RelativeClassOpenRestriction`).
2. `relativeFibreSection_restrictOpen` and
   `polynomialFamilyRelativeClass_specialize` identify its fibre integral at
   each rational parameter with the local term at the root point.
3. `relativeFibreSection_integral_eq` (module `RelativeFibreIntegralConstancy`)
   compares the parameters \(\lambda = 1\), where the polynomial is \((X - a)G\),
   and \(\lambda = 0\), where it is \(X - a\).
4. At \(\lambda = 0\) the root point covers \(Z(X - a)\), so the local term is
   the whole integral. `polynomialZeroIntegral_X_sub_C` identifies this
   integral with the integral for \(X\).

## The thick origin

`polynomialZeroIntegral_pow_eq_nsmul`: if \(k\) is infinite, then for every
\(m\)
\[
  \texttt{polynomialZeroIntegral}(X^m) = m \cdot \texttt{polynomialZeroIntegral}(X).
\]
Choose pairwise distinct \(a_1, \dots, a_m \in k\). Each root point of
\(\prod_i (X - a_i)\) is a simple root of the form above, so each local term
equals the integral for \(X\). The sum formula
`polynomialZeroIntegral_pow_eq_sum` then gives the result.
