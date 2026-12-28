# Both Weyl integrals on the original GL Levi

For a block permutation $\sigma$, put $w_1=\widetilde\sigma$ and let
$w_2$ represent the inverse permutation in the permuted block shape.
The product $r=w_2w_1$ is a signed element of the original Levi.
`totalLift` keeps this representative from the conjugate parabolic to
the twice permuted standard parabolic. `reverseTransport` proves that
it carries the original parabolic and its radical onto their twice
permuted versions, using the Levi normalizer property.

This implements the representative and quotient changes in AGIKMS v3,
§1.7, p. 24 and §§2.1–2.3, for the two directions of the GL block
comparison used in adjunction. The forward common-Levi entry evaluates
the forward Weyl integral at $w_1g$. `reverseEntry_eval` evaluates the
reverse Weyl integral on the input translated by $w_1$, at the argument
$rg$. In particular replacing $r$ by the identity would omit a Levi
translation.

In `realizes_forward` the point on the forward slice conjugates by
$w_1$ to the inversion matrix. In `realizes_reverse` the reverse slice
conjugates by $r$ to the inversion matrix for $\sigma^{-1}$. In each
case `measurePreserving_weylChart` identifies the image measure on
the original Weyl quotient. The return formulas of `MeasuredEntry`
therefore give both common-Levi realizations. `pairedWeyl` combines
these with `BlockExchange` for a common additive Haar measure. Its
inputs are the two unnormalized Weyl integral realizations on the
specified inducing carriers. No convergence region is deduced here.
