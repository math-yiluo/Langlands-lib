# Elliptic orbital integrals of supercuspidal coefficients on GL(n)

`Langlands.JacquetLanglands.GeneralLinearSupercuspidalCoefficientOrbitalStatement`
concerns a positive-rank group `G = GL_n(F)` over a nonarchimedean local field
of characteristic zero. Let `π` be irreducible, square-integrable modulo the
center `Z`, and supercuspidal. Let `μ` be a Haar measure on `G/Z` and `d` the
formal degree of `π` for `μ`, expressed by `IsCentralFormalDegree`.

For every regular elliptic `γ` the statement gives the local distribution
character value `Θ` of `π` at `γ⁻¹`. For every vector `v` and smooth functional
`ℓ`, the inverse matrix coefficient `g ↦ ℓ(π(g⁻¹)v)` has the elliptic
orbital integral

\[
\int_{G/Z}\ell\bigl(\pi((x^{-1}\gamma x)^{-1})v\bigr)\,d\mu(xZ)
  = d^{-1}\ell(v)\Theta .
\]

The proposition includes the pointwise descent of the integrand to `G/Z`
and integrability on that quotient. The same `Θ` works for every vector
and smooth functional.

## Source and normalization

Deligne, Kazhdan and Vignéras, *Représentations des algèbres centrales simples
p-adiques* (1984), Introduction §g, printed pp. 36–37, give the elliptic
coefficient formula in (a) on p. 37. They use the inner product linear in its
second argument, so their coefficient `(π(g)v, w)` is `(v, π(g⁻¹)w)`.
Their formula uses the formal-degree multiple of Haar measure on `G/Z` and
the conjugate of the unitary character at `γ`. With Haar measure `μ` this
gives division by `d`, and the unitary character at `γ⁻¹` equals that
conjugate. A smooth functional is represented by a smooth vector for the
invariant inner product, using the finite-dimensional fixed space for a
compact open subgroup that fixes the functional.

The integration over the full central quotient is the normalization in
the cited formula. The quotient of the elliptic centralizer by `Z` is
compact, so the Weil formula converts this integral to one over the
quotient by the centralizer after accounting for that compact quotient's
volume. A determinant cutoff multiplies the integrand by the value of the
cutoff at `γ`, since the determinant is invariant under conjugation.
