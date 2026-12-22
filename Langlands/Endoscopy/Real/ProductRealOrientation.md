# The two orientations of a signed exponent

Fix an orthogonal degree $2(m+1)$. Let $r(e)$ denote `outerExponent hn e`,
which negates the entry of the signed exponent at `chamberOrder hn none`
and fixes the others. This is an involution and preserves `SignedSpectrum`
since the absolute values stay fixed. The distinguished entry has half-sum
zero by `chamberOrder_rho`. Thus negating it inverts the corresponding
coordinate of the shifted cocycle, as can be checked by evaluating
`torusBase` on the coordinate circle. `elliptic_outer` identifies the
resulting section with the image under `ellipticOuter`.

`factors_iff_positive` writes special orthogonal conjugacy in dual
coordinates by comparing the two components of the semidirect product.
For the other component, apply the outer dual action to the intertwining
equation. It commutes with the Weil action since both act through the
abelian group of signs. By `IsEllipticLift.outer`, the target changes to
the composition attached to $r(e)$, and the component sign of the
intertwiner changes to its negative. Applying this argument in both
directions gives `reflected_iff_negative`.

For any elliptic lift and any section matching the projected trace of the
discrete sum, `pair_iff` proves that at least one of $e$ and $r(e)$ gives
special orthogonal factorization exactly when $e$ has the required signed
spectrum. This follows from `outerFactors_weights_iff` after separating
the two signs. For such an exponent, `both_iff_stable` says that both
factorizations hold exactly when the section is stable under the outer
action. Indeed a pair of opposite transporters gives a negative
self-intertwiner by taking their quotient. Conversely a negative
self-intertwiner changes either available transporter into one of the
other sign.

In particular, stability suffices for the signed spectrum test on weight
cocycles without a separate hypothesis on the dual centralizer. If an
allowed exponent is zero at the distinguished entry, the two choices
coincide and the section must be stable. These results concern dual
conjugacy and leave the real Weyl group unchanged.
