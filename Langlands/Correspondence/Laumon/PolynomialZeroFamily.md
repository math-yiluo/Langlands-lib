# A finite family of polynomial zero schemes

For a polynomial \(F\in R[t]\), `polynomialZeroScheme` is
\(\operatorname{Spec}(R[t]/(F))\). Its inclusion in the affine line is
the spectrum of the quotient map. Given a coefficient map \(S\to R\),
`isPullback_polynomialZero` expresses this inclusion as the pullback of
the origin of the affine line over \(S\) along the morphism with
coordinate \(F\). The proof uses the ring pushout for extending the
principal ideal of the origin. Adjoining a root commutes with changing
coefficients by the ring pushout `isPushout_adjoinRoot_map`. When \(F\)
is monic, the powers of its adjoined root below its degree give the
finite basis used to prove finiteness of `polynomialZeroProjection`.

The polynomial `movingRootPolynomial` in \(t\), with coefficients in
\(k[\lambda]\), is
\[
  \prod_{i=1}^{m}(t-a_i\lambda).
\]
Its zero scheme is finite over \(\operatorname{Spec}(k[\lambda])\).
Evaluating the coefficients at zero gives \(t^m\). Evaluating them at
one gives \(\prod_i(t-a_i)\). If the \(a_i\) are distinct, the linear
factors are pairwise coprime. The Chinese remainder theorem followed by
evaluation in each linear quotient gives `splitRootRingEquiv`, which
identifies that fibre ring with the product of \(m\) copies of \(k\).
The spectrum of this product gives a cover by \(m\) pairwise disjoint
point components. Each component includes into the affine line by evaluation
at its root.
