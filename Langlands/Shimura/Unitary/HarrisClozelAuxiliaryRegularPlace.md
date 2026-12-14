# An auxiliary split place for regular tests

For a unitary datum `D` of degree `r + 1` and a cuspidal spectral presentation
`P`, an `AuxiliaryRegularPlace D P` consists of a rational prime `q` good for
`D` in the sense of `IsDivisionGoodPlace`, a place `v` of the totally real
field above `q` split in the CM extension, and the condition that every CM
place above `q` lies outside `P.exceptional`.

`exists_auxiliaryRegularPlace` allows any finite list of rational primes to
be excluded. Enlarge it by the finitely many bad primes and the primes
below `P.exceptional`. The places of the totally real field above this new
list form a finite set. A split place outside it has the desired properties.

For either CM place `w` over `v`, `AuxiliaryRegularPlace.chart` identifies
the completed algebra with the full matrix algebra of degree `r + 1` over
the completion. If `P.localComponent w` is irreducible and admissible,
`AuxiliaryRegularPlace.nonempty_tests` gives `SplitMatrixTests` for its
representation in the canonical p-adic topology.

## Origin

This selection argument combines `eventually_isDivisionGoodPlace` with
`FiniteUnitary.splitPlaceOutside`. The chart is the component of
`divisionGoodChart` indexed via `finitePlacesAboveTower`. The nonzero
spherical space comes from `P.hasSpectrum`. Transporting admissibility
by `isAdmissible_canonical_iff` then permits `splitMatrixTests_nonempty`.
