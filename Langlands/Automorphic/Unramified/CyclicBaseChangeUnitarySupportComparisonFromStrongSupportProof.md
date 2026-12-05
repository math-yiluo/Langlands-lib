# Cyclic base change comparison for unitary supports from the strong support statement

This file proves `Langlands.Automorphic.IsobaricData.CyclicBaseChangeUnitarySupportComparisonFromStrongSupportStatement` (in `Langlands/Automorphic/Unramified/CyclicBaseChangeUnitarySupportComparisonReductionStatement.lean`) as the theorem `cyclicBaseChangeUnitarySupportComparison_of_strongSupport`. The statement is the implication `Unramified.CyclicStrongBaseChangeSupportStatement → CyclicBaseChangeUnitarySupportComparisonStatement` at the universe parameters `.{uK, uV, uF, uE, uP, uQ}` of both sides. The file does not prove the strong support statement.

## Proof

`cyclicBaseChangeLatticeMap_localSupport` (in `Langlands/Automorphic/Unramified/CyclicBaseChangeLocalSupportComparison.lean`) derives from `CyclicStrongBaseChangeSupportStatement` the lattice identity `cyclicBaseChangeLatticeMap S Ch (localSupportLattice sF) = localSupportLattice sE` for all attached supports `sF` of `DF` at `v` and `sE` of `DE` at `w`, given the σ-lift certification of `Ch`, the degree condition, unitarity of the isobaric data, weak base change, a unique place `w` above `v`, and the identifications `αF`, `αE`.

`CyclicBaseChangeUnitarySupportComparisonStatement` has the same conclusion under these hypotheses and four more: `Ch` is a weak cyclic base change of `S`, `E/F` is unramified at the infinite places, and the supports `sF` and `sE` are unitary. The proof introduces all hypotheses, drops the four additional ones and applies `cyclicBaseChangeLatticeMap_localSupport`.
