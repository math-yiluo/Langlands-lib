# Pinning transports for the covering Levi

In the comparison of Waldspurger §5.4 the torus on the covering Levi
comes with an embedding of the Lie orbit. The construction here applies
the reduction of the relative constant in Mœglin–Waldspurger I.6.3(13)
to `CoveringLevi.MatchedPinning`. It assumes the two pinning transports,
their character and root formulas, the logarithms and the adjointness
squares of `DiagramPinnedReduction`. The continuity of the Weil map,
the signs of the root data and local constancy of the geometric cochain
are also hypotheses.

`pinnedReduction` specializes the common signed model by the logarithm
map. Its two enlargements use the powers of the matched root chart,
which are odd on the support by `powers_odd`. It takes the geometric
root values from the pinning data and the three pairings from the
reduction on the support, the intermediate pairing and the specialization.

`pinnedRealization` supplies the two comparisons up to boundaries by
`PinnedData.represents`, with the given embedding `E.i` and the inverse
of the Lie splitting `E.p`. This makes `Realization.relative` applicable
to this model. It leaves the value of the reference pairing to be
determined on an unramified torus.
