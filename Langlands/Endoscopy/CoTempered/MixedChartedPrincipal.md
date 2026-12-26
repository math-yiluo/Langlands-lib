# Principal Aubert comparison for a charted row pair

The module `Langlands.Endoscopy.CoTempered.MixedChartedPrincipal` states
`MixedKeyRows.ChartedPrincipalStatement` with universes `u uc l t v k i g r o a m z`.
It proves the underlying change of coordinates for any `KeyChange`.

## Mathematical origin

B. Xu, *On Mœglin's parametrization of Arthur packets for p-adic quasisplit Sp(N)
and SO(N)*, Canad. J. Math. 69 (2017), Appendix A, derives compatibility of twisted
transfer with Aubert duality in (A.1) using induction, descent, Jacquet compatibility
and the count in Proposition A.1. AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §4.4, proof of Lemma
4.4.4(1), uses this compatibility for the twisted character identity. Here the
application is to the positive factors in §7.6(c), where the source may contain
a mixed member. The chart and key formulation is a consequence of the principal
transfer and charted key change statements.

## A single change of key

Take `X : KeyChange D H a b β`. By `X.hg` the parameter groups are equal, so
applying `B.index` and using `B.group_eq` twice gives `X.groupIndex : a.G = b.G`.
The predicate `X.HasSourceLevis Jd` asks for `TransportLevis` on
`X.Y.atSource X.groupIndex` with the six properties `TwistedInduction`, `Induction`,
`Descent`, `Jacquet`, `Signs` and `Dual Jd` of `LocalTransportLevi`.

`X.principal_of_levis` applies `TransportXuStatement` to that transport and the
six hypotheses. By `GLTransport.atSource_inputTrace` its input trace is
`(D.L a).extendedTheta`. By `GLTransport.atSource_cuts` with `X.haar` the cut
distribution is `X.twisted`, since the latter evaluates the original cuts on the
pullback along the chart change. This gives
`D.PrincipalAubert a Jd (D.L a).extendedTheta X.twisted`.

## Charted statement

Assume `hK : ChartedKeyChangeStatement` and `TransportXuStatement`. Take the data
of `hK`, including the continuous involution with continuity proof `hc`, the full
map, the family, the two keys with equal parameter groups, a common matching datum,
second countability for the two GL and connected groups, charted keys `Kc` and a
row pair `P`. Fix a duality `Jd`. Assume `HasSourceLevis Jd` for the particular
change of key chosen from `hK hc Kc P` by classical choice. Then

`D.PrincipalAubert a Jd (D.L a).extendedTheta (Kc.twisted P.β)`.

The identity compares the input character at `a` with the twisted character at
`b` in the charts of `Kc`, multiplied by the terminal sign of `P`. Applying it
for every row pair gives the corresponding principal hypothesis at a positive
factor. The existence of suitable Levi data for the chosen transports remains
an assumption. No temperedness of the source key is required.
