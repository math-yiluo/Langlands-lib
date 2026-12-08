# Harris compact traces with equal real stable orbital integrals

`canonicalIntegratedAction_trace_eq_of_stableOrbitalIntegrals` compares the
traces of the canonical compact quotient operators for two real tests and a
shared finite test. It assumes a division datum with connected reductive
rational group and either \(3 \le n\) or a real place other than the
distinguished one. Both integrable adelic tests have positive split centre
averages equal to the corresponding real test times the
central-character-weighted finite test.

The tests use common Haar factors on the real norm-one and finite adelic
groups, with the finite factor also right invariant. Their product in
quotient coordinates is a positive multiple of the canonical Haar measure.
The signed real stable orbital integrals agree for every semisimple class
with real measure data at density scale one. The comparison takes
`UnitarySimilitudeInnerTwistCovolumeStatement`,
`SimilitudeCongruenceVolumeOrderIndependenceStatement`, and
`NumberFieldUnitaryConjugateRepresentativesStatement` as hypotheses.

The compact trace formula evaluates the two traces as rational geometric
sums for the canonical Haar measure. Rescaling to the product Haar measure
multiplies both sums by the same positive scalar. The geometric comparison
identifies the resulting sums, and cancelling the scalar gives equality of
traces. This comparison precedes the finite Hecke isolation in Kottwitz
(1992), §4, pp. 660–661.

`exists_biinvariant_normOneQuotientPointsProductHaar` supplies a finite Haar factor of volume
one on a prescribed compact open level. After identifying the quotient Haar with the product
measure up to scale, right invariance of the finite factor follows by integrating over a
compact neighbourhood of positive finite measure in the real factor.

`LevelHecke.toSchwartzBruhat` packages the coset evaluation of a level Hecke element as a
compactly supported locally constant test. Its action on level-fixed vectors is computed in
`Langlands.Shimura.PEL.HarrisKottwitzHeckeIntegration`.
