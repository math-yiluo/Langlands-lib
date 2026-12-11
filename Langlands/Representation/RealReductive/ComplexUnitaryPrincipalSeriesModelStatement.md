# Unitary Hilbert model of a complex minimal principal series

Let `ds` be a list of \(n\) characters of \(\mathbb C^\times\). Each character is unitary when the real part of its `ComplexCharacterData.exponent` is zero. `ComplexUnitaryPrincipalSeriesModelStatement` asserts that the normalized minimal principal series of `ds` has a model in `ComplexGroupRepresentation n`, whose fields give a strongly continuous irreducible unitary Hilbert action and its differentiated Lie action.

The linear equivalence `S` identifies the \(U(n)\)-finite functions of `complexStandardModule n ds` with the \(U(n)\)-finite vectors of the Hilbert action. It intertwines the compact actions when the two presentations have the same unitary matrix, and it intertwines the real infinitesimal actions after complexification.

The construction combines `complexStandard_isUnitarizable_of_tempered`, `complexTemperedStandardIrreducible`, and `UnitaryGlobalizationStatement`. Wallach, *Real Reductive Groups I*, Theorem 6.A.4.2, printed pp. 221–224, gives the general globalization result. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, §3.2, (3.3)–(3.5), printed p. 109, uses this principal series at the cohomological parameters.
