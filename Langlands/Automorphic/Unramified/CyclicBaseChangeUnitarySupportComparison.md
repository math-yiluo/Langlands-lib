# Cyclic base change of unitary supercuspidal supports

`cyclicBaseChangeUnitarySupportComparison` proves `CyclicBaseChangeUnitarySupportComparisonInTypeStatement.{uK, uV, uP}`, the abbreviation for `CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, 0, 0, uP, uP}`. The number fields `F` and `E` lie in `Type`, and both isobaric presentations use universe `uP`.

## Statement

Let `S` be a cyclic step of p-adic fields of prime degree with a weak cyclic base change `Ch` of supercuspidal classes, certified by σ-lifts for every `σ ≠ 1`, and let `E/F` be a cyclic extension of number fields of the same degree, unramified at the infinite places. Let `DE` over `E` and `DF` over `F` be unitary isobaric data, `DE` a weak base change of `DF`, and `v` a finite place of `F` with a unique place `w` of `E` above it, with identifications of the base and top fields of `S` with the completions at `v` and `w` that commute with the completion map. If the local supercuspidal supports `sF` of `DF` at `v` and `sE` of `DE` at `w` consist of unitary classes, the lattice map of `Ch` sends the lattice element of `sF` to that of `sE`. This is clause N′ of `CyclicStrongBaseChangeSupportStatement` (the support form of Arthur–Clozel 1989, Chapter III, Theorem 5.1) for unitary supports.

## Proof

The proof applies `cyclicBaseChangeUnitarySupportComparison_of_cuspidalLift` (`CyclicBaseChangeUnitarySupportComparisonProof.lean`) to the following published theorems.

- `TraceFormula.cuspidalCyclicBaseChangeLiftAnyDegree` (`Langlands/TraceFormula/CuspidalCyclicBaseChangeLiftAnyDegreeProof.lean`), which proves `CuspidalCyclicBaseChangeLiftAnyDegreeStatement` at universes `0, 0, 0`.
- `Unramified.isobaricWeakBaseChangeLocalSupport` (`IsobaricWeakBaseChangeLocalSupportProof.lean`), which proves `IsobaricWeakBaseChangeLocalSupportStatement` at universes `uK, uV, 0, 0, uP, uP`.

The page `CyclicBaseChangeUnitarySupportComparisonProof.md` describes the reduction and records which clauses of the cuspidal lift it uses.
