# Absolute comparison in the coordinates of a covering Levi

`CoveringLevi.MatchedExpansion.compare` combines the group orbit
expansion with transport to the pinned Lie factor. Given a matched
expansion at a twist, compatible characters and a rational vector whose
extension is the transported refined point, it gives

\[
 \Delta(\gamma,\phi(y,X))\,\omega(a)
   = \kappa_y\,\Delta_y(\bar Y,Y).
\]

Here the left side uses `ClassDescent.factor` and the refining
transporter. The vector \(Y\) is specified by the image of
`scOrbitPoint`, which uses the **inverse** of that transporter. The scalar
`MatchedExpansion.scalar` is the group multiplier times the base value
of the matched Lie factor divided by the base value of the pinned Lie
factor. It uses no choice of refined class, transporter or face.

The proof applies `ClassDescent.factors_at` to rows evaluated with the
matched Lie factor. `MatchedExpansion.transporter` translates the initial
transporter by a rational lift of the inverse refining element.
`CharacterTransport.projected` uses the coboundary relation to get a
fixed dual point, and `pullback` identifies it with the restriction of
the diagram parameter. Naturality of the pairing then gives
`CharacterTransport.pulls`. The factor comparison `Transport.factor_mul`
changes the base value without changing the point.

For the normalization, `scalar_relative` assumes a common root match,
a compatible change of pinning and membership in the two specified
cosets. Equality of the Lie base values cancels the ratio. Evaluation
on the cosets leaves the relative constant, which `scalar_one` evaluates
at one using the matched pinning's `FrobeniusTest`. These are conditions
on the input data. This module does not construct the matched expansion
or verify the Frobenius test for a particular diagram.
