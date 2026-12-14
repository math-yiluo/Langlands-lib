# Hecke differences of cuspidal datum packets

Fix a section for a tuple of split-trivial cuspidal realizations and two
smooth compactly supported profiles. `datumPacketOnGroup` evaluates the
packet on the full adelic group. `IsDatumPacketHeckeDifference` says that
for every finite sampling of a specified standard spherical Hecke operator,
the second packet equals the sampled right translates of the first packet
minus the prescribed standard Hecke scalar times the first packet.

`datumProfilePairing_heckeDifference_zero` shows that the second packet
pairs to zero with a canonical vector having the prescribed standard
Hecke scalars at that place. This implication applies to any block count.
It assumes the pointwise packet identity and does not construct the second
profile.

The proof uses `generalLinearCuspidalDatumPacketUnfolding` to identify the
packet with the pullback of a continuous function on the positive rational
quotient. Thus it is invariant under both rational points and the positive
split centre. The latter invariance allows every right translate to be
replaced by the translate by its projection to the norm-one group.
`memLp_datumPacketOnQuotient` gives both square-integrable classes, and
`normOneL2RightTranslate_difference_eq` passes the pointwise difference
to the quotient. In `datumProfilePairing_difference_zero` the adjoint
sum has conjugated weights and inverse translates, so
`inner_normOneL2RightTranslate_difference` gives vanishing of the inner
product. Finally `exists_canonicalHeckeSamples` supplies a common sampling
for the pointwise formula and the adjoint eigenvalue equation.
