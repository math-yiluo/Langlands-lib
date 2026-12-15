# Matched unit factors for arbitrary central Haar measures

`KPTraceCoverData.scaledUnitMatch` concerns a tame finite place where the
linear and covering characters are trivial on the central intersections with
the integral subgroup and its chosen lift, respectively. They are required
to be the restrictions of a compatible pair of global characters. Assuming
`kpTraceTameUnitTransfer`, the central averages of the rescaled unit tests
satisfy `kpTraceFiniteMatch`.

The functions `scaledLinearUnit` and `scaledCoverUnit` multiply the original
unit tests by the reciprocal central volumes. The scales are positive and depend only on the measures and subgroups. The
covering scale uses the full preimage of the integral subgroup, since all
kernel translates of the lifted subgroup contribute to the integral. The
proof transports the restricted character back from twisted coordinates,
then uses `localEmbedding_inl` and global compatibility to evaluate it on
the kernel. The two scale lemmas in `KPTraceUnitScale` now give normalization
at the identity, and each scale equals one if the corresponding original
average already had that value. By `kpTrace_centerAverage_rescale` the
scalars can be moved to the central Haar measures. Commutativity of the
centres supplies right invariance, so `tameUnitMatch` applies.
