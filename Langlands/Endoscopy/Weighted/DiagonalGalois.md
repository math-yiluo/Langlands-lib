# Descent of the diagonal affine charts

For a diagonal pencil over a finite extension \(K/k\) of finite fields, let
\(A\) be the coordinate ring of either chart in `DiagonalDeck`. The ring
`rationalPatch` is a \(k\)-form of \(A\). The action of the abstract group
\(\mu_n(K)\) on \(A\) descends to this form.

First `DiagonalChart.liftOver` and `ringHom_ext` express the universal
property of the chart with a specified ring map on the coefficient field.
Use that map to give the target its algebra structure and apply the algebra
universal property.

For \(\tau\in\operatorname{Gal}(K/k)\), `transport` acts by \(\tau\) on
coefficients, fixes \(t\), and sends \(z_\sigma\) to \(z_{\tau\sigma}\).
Both coefficients of the equation indexed by \(\sigma\) go to the
corresponding coefficients indexed by \(\tau\sigma\), so the map is
well defined. Checking the group laws on the same generators gives
`descent`. The fixed subalgebra \(B\) is `rationalPatch`. Applying
`SemilinearGaloisAction.descentEquiv` gives `splitEquiv`
\[
  K\otimes_k B \simeq A,\qquad c\otimes b\longmapsto cb .
\]

The deck transformation for \(\xi\) scales \(z_\sigma\) by \(\sigma(\xi)\).
Thus transport sends this multiplier to \((\tau\sigma)(\xi)\), proving
commutation. Each transformation and its inverse preserve \(B\), so
restriction gives `rationalDeck` with the same group laws. This computation
derives the descent directly from the two diagonal presentations.
