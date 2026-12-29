# Discrete comparison from stabilization and packet transfer

`AssemblyResultsStatement` is a specialization of `SimpleAssemblyStatement`
for the passage from stabilized trace identities to a discrete Hilbert sum.
The classification motivating the comparison is Arthur, *The Endoscopic
Classification of Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and
(1.5.3)–(1.5.5), and Mok, arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2 and
(2.5.1)–(2.5.8).

The global theorem hypotheses are `SpectralStabilizationStatement`,
`Descent.TripletDescentStatement`, `HeckeConstituentStatement`,
`HeckeRealizationStatement` and `HeckeRealization.Laws`. The construction
of local actions and the comparison of closed summands require no further
general theorem hypotheses here.

Take twisted comparison data and a formula satisfying induction and
separation. The conclusion gives `U.Conclusion`. For each of its comparisons
and each parameter datum as in the statement, one spectral expansion
satisfies `AtParameters` and works for all the simple sites. Assume the
lower degree condition, frames, the spectral and local models for the family,
and `PrincipalPlaces` at the chosen site. The original spectrum decomposes,
with the same closed fibres as the enlarged display, and there is a principal
matching. Each such matching gives `SiteComparison` for the indicated stable
and proper rows.

In particular, assume `HeckeData.Covers` for the finite levels and
`LocalInvolutions`. Assume `G.X.D.CompactAt a` at every infinite place `a`,
so replacing the `a` coordinate of a member of the archimedean compact
subgroup by that of another member preserves membership in that subgroup.
Supply packets satisfying `LocalPacket.Transfers`
on the enlarged display. There are actions realizing these local models and
satisfying the trace comparison `Matches` there. On the original display,
`Assembled` gives the two trace sums and the isometric equivalence of the
full discrete space with the Hilbert sum, including the inverse images of
the coordinate ranges and equivariance on symmetric tests. The sign and
copy type come from the packets. Transfer at the levels, the prescribed
multiplicities and the choice of packet data remain application inputs.
The comparison makes no uniqueness assertion for representatives within
an outer orbit.
