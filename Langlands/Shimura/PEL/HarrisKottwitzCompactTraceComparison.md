# Harris compact traces with equal real stable orbital integrals

`canonicalIntegratedAction_trace_eq_of_stableOrbitalIntegrals` compares the canonical compact
trace operators obtained from two real tests with the same finite test. Each adelic extension
has a positive-split-centre average given by the corresponding real test times the
central-character-weighted finite test.

The compact trace formula evaluates the two traces as rational geometric sums with the same
canonical Haar measure. Rescaling the ambient measure to the product Haar measure multiplies
each sum by the same positive scalar. The geometric comparison for this product measure uses
equality of the real stable orbital integrals, the hermitian-twist covolume comparison, finite
order independence and the rational representative theorem. Cancelling the rescaling gives
the trace equality.

`exists_biinvariant_normOneQuotientPointsProductHaar` supplies a finite Haar factor of volume
one on a prescribed compact open level. After identifying the quotient Haar with the product
measure up to scale, right invariance of the finite factor follows by integrating over a
compact neighbourhood of positive finite measure in the real factor.

`LevelHecke.toSchwartzBruhat` packages the coset evaluation of a level Hecke element as a
compactly supported locally constant test. Its action on level-fixed vectors is computed in
`Langlands.Shimura.PEL.HarrisKottwitzHeckeIntegration`.
