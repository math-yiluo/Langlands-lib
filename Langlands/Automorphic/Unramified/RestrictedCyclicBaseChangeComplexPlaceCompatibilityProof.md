# Restricted complex-place compatibility of cyclic weak base change

`restrictedCyclicBaseChangeComplexPlaceCompatibility` proves
`RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement.{uF, uE, uV, uW}`.
The field universes `uF` and `uE` and the spectral presentation universes
`uV` and `uW` are independent. For a cuspidal source over `F` and a unitary
isobaric weak lift over `E` satisfying the statement's hypotheses,
attachment of a parameter list at a complex place `v` of `F` is equivalent
to attachment of its transport at each `w` above `v`. The transport applies
complex conjugation to the character data when the chosen completion
coordinates differ by conjugation. [Target statement](RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement.md)

The proof applies `restrictedCyclicBaseChangeComplexPlaceCompatibilityReduction`.
The theorem `isobaricWeakBaseChangeHeckePairMatching` supplies cofinite
Euler-factor matching for the ordinary and dual pairs with Hecke
characters. The theorem `pairFamilyArchimedeanGammaOrder` then compares
the sums of the archimedean gamma orders. The reduction uses
`complexWeightTwistIsolation` to extract separate multiset comparisons
for the exponents of `z` and of `z̄` at `v`. The theorem
`isobaricWeakBaseChangeComplexParameterStability` identifies the transported
upper lists above `v` up to permutation, so the reduction can cancel the
common multiplicity `[E : F]` in both comparisons.

The two applications of `isobaricComplexParameterUnlinked`, over `F`
and over `E`, give the hypotheses for `complexUnlinkedParameterRecovery`.
After transport to the same coordinate, recovery pairs the two exponent
multisets and identifies the character lists up to permutation. The
reduction uses this permutation and the involutivity of transport to
obtain both directions of the parameter equivalence. [Proof of the reduction](RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionProof.md)
