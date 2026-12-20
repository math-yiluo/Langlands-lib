# Sector identities with a fixed supercuspidal place

`KPTraceCoverData.HasSectorOrbitalProducts` requires `HasOrbitalProducts`
on $Y\setminus\{i\}$ for all sufficiently large finite sets $Y$ ordered by
inclusion. The sector summands in the sum must lift the prescribed ordinary
representation outside $Y\setminus\{i\}$, in particular at $i$. Within each
such set there is a single choice of complex coefficients for all tuples of
regular power tests having an elliptic power factor. The coefficients may
depend on the set.

`eventually_orbitalProducts` derives this condition over a totally complex
number field in rank at least two. It takes a nonzero finite invariant
quotient measure, a discrete sector expansion with local models, an ordinary
cuspidal source trivial on the split centre and spherical at infinity,
irreducible metic witnesses, compatible central characters and local
fixed-centre targets. It requires a supercuspidal source component at $i$
and a further place distinct from $i$. The statement works with arbitrary
Haar measures for the twisted local groups.

The proof lifts the Haar measure on the norm-one linear group to the covered
quotient. It chooses central measures by `exists_archRestrictedTensor` and
uses `RealizesRestrictedTensor.exists_detectingOrbitalPair` at infinity.
`HasDetectingOrbitalPair.eventually_data` gives tame targets, averaged tail
units and ordinary source detection simultaneously on a tail of the finite
sets. `IsFixedCentreTarget.cuspidal` and
`HasCuspidalTarget.selectingCuspPair` give the selector at $i$. On the tail
where $i\in Y$, inserting $i$ into $Y\setminus\{i\}$ recovers $Y$, so
`exists_orbitalProducts` applies using `kpSphericalOrbitalTransfer`.
