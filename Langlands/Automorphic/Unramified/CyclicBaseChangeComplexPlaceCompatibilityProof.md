# Complex-place compatibility of cyclic weak base change over a CM field (proof)

The theorem `cyclicBaseChangeComplexPlaceCompatibility` in
`Langlands.Automorphic.Unramified.CyclicBaseChangeComplexPlaceCompatibilityProof` proves
`CyclicBaseChangeComplexPlaceCompatibilityStatement.{uF, uE, uV, uW}`, with independent field
universes `uF`, `uE` and spectral presentation universes `uV`, `uW`
([statement and sources](CyclicBaseChangeComplexPlaceCompatibilityStatement.md)). For a CM field
`F`, a cyclic Galois extension `E/F` of any degree, a cuspidal realization `S` over `F` with
unitary central character and unitary isobaric data `D` over `E` that are a weak base change of
the singleton of `S`, for every complex place `v` of `F` and every place `w` of `E` above `v`, a
list `ds` is a parameter of the singleton at `v` if and only if
`complexPlaceParameterTransport v w ds` is a parameter of `D` at `w`. No finite place and no supercuspidal component enters, and the degree `[E : F]` need
not be prime.

## Proof

The theorem applies `cyclicBaseChangeComplexPlaceCompatibilityReduction`
([proof of the reduction](CyclicBaseChangeComplexPlaceCompatibilityReduction.md)) to the
following theorems of the Library, which prove its hypotheses:

- `pairFamilyArchimedeanGammaOrder` (module
  `Langlands.Automorphic.Unramified.PairFamilyArchimedeanGammaOrderProof`): cofinitely matching
  pair families have equal sums of archimedean gamma orders;
- `isobaricWeakBaseChangeHeckePairMatching` (module
  `Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeHeckePairMatchingProof`): the twisted
  lower pairs and the upper pairs with a Hecke character and its norm pullback match
  cofinitely;
- `isobaricWeakBaseChangeComplexParameterStability` (module
  `Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeComplexParameterStabilityProof`): the
  transported parameters of a weak base change above a complex place agree up to order;
- `Langlands.LocalFactor.Archimedean.complexWeightTwistIsolation` (module
  `Langlands.Global.RankinSelberg.ComplexWeightTwistIsolationProof`): twists of large weight
  isolate the `z` and `z̄` exponents at one place;
- `isobaricComplexParameterUnlinked` (module
  `Langlands.Automorphic.IsobaricComplexParameterUnlinkedProof`), used once over `F` and once
  over `E`: parameters of unitary isobaric data at complex places are unlinked;
- `Langlands.Archimedean.complexUnlinkedParameterRecovery` (module
  `Langlands.Representation.Archimedean.ComplexUnlinkedParameterRecoveryProof`): an unlinked
  list is determined up to order by its two exponent multisets.

The reduction compares, for twists by Hecke characters of large weight at `v`, the archimedean
gamma orders of the pair of `S` with those of the pairs of the constituents of `D`, isolates the
exponents at `v`, cancels the multiplicity `[E : F]` (which is positive), and recovers the
parameter from its exponents by unlinkedness; both directions of the equivalence follow by
uniqueness of parameters up to order and the involutivity of transport.

## The restricted form

`RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement` is the same conclusion under
further hypotheses (prime degree, two conjugate finite places with a single place above each,
supercuspidal components there). `CyclicBaseChangeComplexPlaceCompatibilityStatement.restricted`
(module `Langlands.Automorphic.Unramified.CyclicBaseChangeComplexPlaceCompatibilityRestricted`,
[page](CyclicBaseChangeComplexPlaceCompatibilityRestricted.md)) derives it from the statement
proved here at the same universes.
