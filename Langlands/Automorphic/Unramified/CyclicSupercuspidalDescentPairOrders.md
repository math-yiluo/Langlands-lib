# Supercuspidal descent from the pair gamma orders

`restrictedCyclicWeakBaseChangeSupercuspidal_by_pairOrders` proves
`RestrictedCyclicWeakBaseChangeSupercuspidalStatement` at all four universe
levels. It is the specialization of
`restrictedCyclicWeakBaseChangeSupercuspidal_of_pairMatching` to the
cofinite pair Euler matching `isobaricWeakBaseChangePairMatching`.

Let `E/F` be Galois of prime degree `l`, unramified at the infinite places,
let `w` be the only place of `E` above the finite place `v`, and let `T` be a
cuspidal weak base change of the unitary cuspidal class `S` whose component
at `w` is supercuspidal in the presentation `P`. The proof uses only these
hypotheses. It does not use the second place `v'`, `w'` or the
supercuspidality of `P` at `w'`.

1. The contragredients `Sd`, `Td` are unitary cuspidal
   (`cuspidalUnitaryContragredientExistence`), and `Td` is a weak base
   change of `Sd`
   (`IsoClass.isWeakBaseChangeOf_of_isContragredientOf`). Irreducible
   admissible presentations (`exists_irreducibleCuspidalPresentation`)
   give the self-pair setups `S × Sd` over `F` and `T × Td` over `E` with
   standard additive characters (`standardCuspidalPairTwistSetup`). The
   equal-rank twist engine, obtained from the ordinary place tests, gives
   their twisted functional equations.
2. A generator of the norm-kernel characters of `E/F`
   (`HeckeCharacter.cyclicNormKernelCharacter`) is a character `η` of order
   `l`. Its powers are trivial on norms. Since `E/F` is unramified at
   infinity, the archimedean idele norm is surjective, and the powers of `η`
   have trivial archimedean component
   (`IsTrivialOnNorm.hasPrescribedInfinityComponent_one`).
3. `isobaricWeakBaseChangePairMatching`, applied to the singleton
   families, matches the Euler factors of `T × Td` with the product over
   `j < l` of those of `S × Sd` twisted by `η ^ j`. The two-family gamma
   comparison `pairRankFamilyGammaOrder` then gives, at every complex `s`,
   the order of the gamma factor of `T × Td` at `w` as the sum over `j` of
   the orders of the gamma factors of `S × Sd` twisted by `η ^ j` at `v`.
   The sum over the places above `v` has the single term `w`.
4. Each twisted gamma order at `v` is nonnegative at a real point
   `s ≤ 0`. The reflected L-polynomial of the unitary generic dual pair
   does not vanish at `1 - s`, where the real part is at least one
   (`unitaryGenericLPolynomialNonvanishing`). The order of the rational
   gamma expression is then the forward root multiplicity. Hence the
   untwisted gamma order at `v` is at most the upper order at `w`.
5. The upper pair is a unitary supercuspidal self-pair. By
   `unitarySupercuspidalLocalDualPairGammaOrders` its gamma order is
   nonpositive at negative real points and equals one at zero. The
   untwisted lower order at `v`, read in the presentation of `S` by
   `standardCuspidalPairTwistSetup_dualPair_gamma`, has the same bounds.
6. `supercuspidal_of_selfPairGammaOrder_on_nonpos` turns these bounds for
   the unitary generic component of `S` at `v` into supercuspidality.
   `isSupercuspidal_iff_padicObject` gives the component condition of
   `IsoClass.HasSupercuspidalComponent`.

The module uses local `AddCommGroup` instances on the submodule carriers
and a raised heartbeat limit for the two local gamma lemmas and the main
theorem.

[Local order criterion](../../Representation/RankinSelberg/NonpositivePairGammaOrder.md)
[Archimedean norm surjectivity](../../Global/Arithmetic/UnramifiedInfiniteNormCharacter.md)
[Two-family gamma orders](PairFamilyGammaOrderProof.md)
[Pair Euler matching](IsobaricWeakBaseChangePairMatchingProof.md)
