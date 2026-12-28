# Proof of the common simple-site conclusions

`criticalSites` uses `U.admissible` and `Q.symmetric` for the first two
conclusions. On simple sites the ordinary data supply `central`, and the
off-site hypothesis handles the complement.

`J.framesOfMaximalCompact` combines the maximality and half-mass
hypotheses with `commonNorms` from the ordinary data. The resulting
resolutions satisfy `spectralBounds` simultaneously for every radius and
class. For coverage use `partition_of_spherical` with `heckePartition`
and the spherical model provided by `Q`, then specialize the partition
to the diagram's transfer.

For a block realization, apply the assumed identity-test theorem with
the full finite level `X.D.Kf`. Its reductivity, central and joint
conditions come from the induction model, the chart and the block
realization. The value one at the identity gives the nonvanishing
required in `simpleGlobal`. With the finite and infinite models, the
local transfer, assembly and family projection lemmas in
`SimpleGlobalLemmas` now give the range inclusion and surjectivity.

Finally apply `criticalCoefficients` with `kerOneFacts` and
`kappaOrders`. In the formula for `arthurCoefficient` the factor
`k Ac` is one. The order identity `P.order_eq` identifies the remaining
ambient order with the diagram's `modelOrder`, leaving precisely
`HeckeCentre.weight`. In the subsingleton case the half-weight
conclusion of `criticalCoefficients` transfers to the complex scalars.
