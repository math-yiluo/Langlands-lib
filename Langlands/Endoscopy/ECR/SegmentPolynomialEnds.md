# Differentiating both ends of a segment variable

In the integral polynomial ring on segments, `baseDerivation ρ` kills
$X_\Delta$ unless the base of $\Delta$ equals $\rho$. On a match it
returns the variable for the segment starting at member one with length
reduced by one, or the unit for a singleton. This is the first-member
counterpart of `Aubert.SegmentEndDerivation.endDerivation`.

For $\Delta$ of length at least two, `factor` lists the four possibilities
for keeping or deleting its last and first members, in that order. This
order follows `SymmetricBlocks.Endpoints` for special quotients. Deleting
both gives `baseTail` applied to `dropLastNonempty`, hence the unit for
length two, and otherwise a variable with base $\Delta(1)$ and length
$\ell(\Delta)-2$. The reverse order gives the same expression by the
definitions (`tails_eq`).

`factor_ends` proves the two derivation rules of `EndpointProduct.Ends`.
The last member survives deletion of the first by the twist addition
law. A repeated deletion at the same end gives zero by injectivity of
segment members, or by the derivative of the unit. `residual` uses the
Leibniz rule to show that a product whose factors miss each of the two
specified tests is killed by both derivations.

This polynomial calculation models the repeated segment and its
shortening before Lemma C.3.1 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3. It uses the segment polynomial conventions of
`Aubert.ZelevinskyPolynomial`. The identification after evaluation with
Jacquet restriction on products is separate.
