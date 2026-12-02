# Tangent curves of the Harris similitude group

For `x = (c, X)` in `harrisRealForm`, the curve `harrisExpCurve x hx` has
matrix at place `j` equal to `exp(t X_j)` and multiplier `exp(t Re(c))`.
The signature adjoint commutes with the exponential. Each matrix `X_j`
commutes with its signature adjoint since their sum is scalar. Their
exponentials therefore multiply to the scalar multiplier. The curve has
entrywise tangent `x` according to `IsHarrisTangent`.

This realizes the real matrix Lie algebra of the product description of
Kottwitz (1992), p. 655, by the matrix exponential. The Lie algebra action
along these curves is the infinitesimal action in the sense of
Knapp–Vogan (1995), Introduction, (0.5).

`harrisLieConjugation` is the conjugate-linear involution
`(c, X) ↦ (conj c, conj c · 1 − σ(X))`, where `σ` is the product signature
adjoint. Its fixed space is `harrisRealForm`. The two fixed elements
`x + conj(x)` and `i(x − conj(x))` span `x` over `ℂ`, so the real form
spans the entire complex Harris Lie algebra.
