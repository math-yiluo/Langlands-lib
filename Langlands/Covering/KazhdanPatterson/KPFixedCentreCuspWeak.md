# A weak lift from a single detecting cuspidal tuple

`KPTraceCoverData.IsWeakFixedCentreLift` describes a discrete genuine
summand with central action $\Omega$ that lifts the ordinary source at all but
finitely many places. This groups the first three conditions on the competitor
in `KPFixedCentreIrreducibleMeticGlobalLiftStatement`.
`KPTraceCoverData.exists_weakLift_of_cuspPowerTuple` produces such a lift
together with local models of that summand with nonzero
traces on the prescribed tests. The result is conditional on a totally complex
number field, the hypotheses on the cover, measures and ordinary representation
in `eventually_cuspProducts`, a fixed-centre target at each finite place and one
detecting tuple. Spherical orbital transfer is supplied by
`kpSphericalOrbitalTransfer`.

The tuple on a finite set $Y_0$ must satisfy `IsCuspPowerTuple`. This requires
regular power support at each coordinate, elliptic power support somewhere and
witnesses to cuspidality for the ordinary star pullback and for the cover.
The witnesses may coincide. Detection means that every target distribution
character on its coordinate is nonzero. The proof does not construct such a
starting tuple or assert matching at the exceptional places or uniqueness.

## Proof

The local lemma `exists_detectingRegularPower` starts from a nonzero character
trace by `CharacterSeparation.exists_distribution_ne_zero`. It applies
`exists_kpFreePowerTest` to the singleton family consisting of the target.
Irreducibility, genuineness and the scalar action used there are part of the
fixed-centre character lift. This replaces the test by one supported over
regular powers with the same trace.

`HasSectorCuspProducts.select` chooses a set $Y$ containing $Y_0$ on which the
sector trace product identity holds. At each new place it uses the local lemma.
The old coordinates are unchanged, so all three witnesses persist. Since the
product of target traces is nonzero, `HasKPWeightedTraceProduct.exists_nonzero`
selects a single summand matching off $Y$ whose traces are all nonzero on the
enlarged tuple. Restricting the trace conclusions back to $Y_0$ and applying
`LiftsOutside.eventually` gives the claim.

For the global application, `IsKPDiscreteFamily.exists_sectorExpansion`
extends the empty family with the impossible extra condition to a full
central sector expansion. `exists_sectorModels` gives its local models.
`eventually_cuspProducts` now supplies the identities for selection.
Membership in this expansion gives both discreteness with the required
coefficient character and the stated central action.
