# Homology under an ordered relabeling of cuts

For a finite ordered set of cuts, `Diagram.HomologyConcentratedAt m` means
that in every degree other than `m`, every cycle belongs to the incoming
image. In degree zero that image is zero. No nonvanishing is required at `m`.

`ReindexComparison.homologyConcentratedAt_iff` transfers this condition in
both directions. This is a consequence of the signed cut differential.
The order isomorphism gives a bijection on subsets of each cardinality,
and the given comparison identifies the summands. On a vector supported
in one summand, the differential is its signed outgoing sum with coordinate
insertions. The outgoing sum identity in `TerminalReindex` then gives
commutation with the degree equivalences. Linearity extends the identity
to all vectors. In positive degrees the previous degree equivalence is
surjective, so the incoming images correspond. Injectivity handles the
zero degree and reflects the vanishing of every differential.
