# Comparing the relative constant with a reference pinning

`CoveringLevi.MatchedPinning.FullReduction` adapts the calculation of
`MatchedFullReduction` to the covering Levi in Waldspurger §5.4,
pp. 154–155. The explicit relative constant of `CoveringLevi.MatchedPinning`
uses the same ambient transfer roots. The root map from the covering Levi
is allowed to omit asymmetric roots. The comparison uses no bijection of
that root set with the full ambient one.

The hypotheses include the coroot system, odd multiplicities on the
support, norm roots on both sides, a Weil lift, the signs, the values at
the semisimple point and local constancy. The two enlargements come with
the pairings and naturality squares of the reduction. There is a
specialization of a Weyl model with adjoint evaluation of periods.
`Realization` includes the field embedding and two explicit boundaries
identifying the full cycles with those from the model. This is a
criterion for comparison given such specializations.

`FullReduction.relative` first forms the relative geometric cycle, using
the inverse Lie cocycle, and verifies the values of its point component.
The inner geometric and dual cycles lift through the two enlargements.
Naturality compares their pairing to that on the full coordinates.
`Specialization.pair_eq` evaluates the latter on the model using the two
boundaries. The formula for the corrected relative constant in
`DiagramReduction` then gives the inverse model value.

Consequently two realizations with the same bundled Weyl model have equal
relative constants. `Reference` includes one such realization at a
pinning with the integral data of `LeviUnramifiedPinning` over a normal
splitting field. `Reference.normalized` applies the Frobenius calculation
there and transports the value one, without requiring the other matching
torus to be unramified. `Reference.multiplier` applies the absolute
formula with the character restriction. Its result is the source
extension value divided by the target extension value, including when
the chosen points lie outside their respective unit cosets.
