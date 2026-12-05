# Unitarity of the supports of a weak cyclic base change

Let `S` be a cyclic prime-degree step `M/L` of p-adic fields and `Ch` a weak cyclic base change of `S` (`Langlands.Henniart.Numerical.IsWeakCyclicBaseChange`). The main result, `Langlands.Henniart.Numerical.CyclicPrimeStep.isUnitary_of_isSupercuspidalSupport`, says the following. Let `τ` be a smooth representation of `GL_n(M)` such that `Ch k π`, read as cuspidal data by `supercuspidalSupportDatum`, is a supercuspidal support of `τ`. If the central character of `τ` takes values of absolute value one, then every class of `Ch k π` is unitary (`CuspidalDatum.IsUnitary`). Such a `τ` is irreducible, because `IsSupercuspidalSupport` includes irreducibility.

The file also proves `Langlands.Automorphic.IsobaricData.isUnitarySupport_iff`: a local support `s` satisfies `IsUnitarySupport K s` exactly when the cuspidal datum of every class of `s` is unitary.

## Local lemmas on scalar characters

These lemmas live in the namespace `Langlands.PadicField.TopologicalData`.

- `IsSupercuspidalSupport.hasScalarCharacter_prod`: if `s` is a supercuspidal support of `π`, then `π` has the product of the scalar characters of the data of `s` as its central character. The proof follows `isUnitaryCentralCharacter_of_isUnitaryLatticeSupport`. `SegmentFullJacquet.exists_hasScalarCharacter` and `CuspidalDatum.scalarCharacter_eq_of_isRepresentedBy` identify the character of each block. Then `hasScalarCharacter_normalizedProductInduced` gives their product on the normalized induction, and `HasScalarCharacter.of_isSubquotient` passes it to the subquotient `π`.
- `CuspidalDatum.isUnitary_of_norm_scalarCharacter`: a cuspidal datum whose scalar character has absolute value one is unitary. `supercuspidalRealUnitarization` gives a real `t` such that the twist of the representative by `|det|^t` is unitarizable. On a unitarizable representation the scalar character has absolute value one (`UnitaryWeylRigidity.norm_eq_one_of_isUnitarizable`). The twisted character has absolute value `|a|^{rank · t}` on scalars (`norm_determinantPowerCharacter_scalar`), so `BernsteinProductPositivity.exponent_eq` gives `rank · t = 0`, hence `t = 0`.
- `CuspidalDatum.exists_norm_scalarCharacter_eq_rpow`: the absolute value of a scalar character is a real power of the normalized absolute value, by `BernsteinProductPositivity.exists_hasBernsteinCentralExponent`.
- `CuspidalDatum.scalarCharacter_fieldPullback`: pulling a class back along a bicontinuous field automorphism `σ` composes its scalar character with `σ`. The pulled-back representative has that scalar character because `σ` maps scalar matrices to scalar matrices.
- `CuspidalDatum.isUnitary_of_norm_prod`: suppose the data of a nonempty multiset have scalar characters with a common absolute value `f`, and their product has absolute value one. Then `f^{card s} = 1` with `f ≥ 0`, so `f = 1`, and every datum is unitary by `isUnitary_of_norm_scalarCharacter`.

## Galois conjugates and the structure of `Ch k π`

These lemmas live in the namespace `Langlands.Henniart.Numerical.CyclicPrimeStep`.

- `normalizedAbs_galoisAutomorphism`: the normalized absolute value of `M` is invariant under `Gal(M/L)`. It is the normalized absolute value of `L` composed with the norm (`LocalClassField.normalizedAbs_relative_norm`), and the norm is Galois invariant (`Algebra.norm_eq_of_algEquiv`).
- `norm_scalarCharacter_galoisConjugate`: Galois conjugation (`galoisConjugate`, a field pullback) preserves the absolute value of the scalar character. Combine `scalarCharacter_fieldPullback`, `exists_norm_scalarCharacter_eq_rpow` and `normalizedAbs_galoisAutomorphism`.
- `exists_norm_scalarCharacter_uniform`: the classes of `Ch k π` have scalar characters with a common absolute value. The case split is that of the slope bound in `Langlands/Correspondence/HenniartBaseChangeSlopeProof.lean`. If no nontrivial character of `S.normCharacters` fixes `π`, clause (W3a) makes `Ch k π` a single class. Otherwise a nontrivial `η₀` in `S.normCharacters` fixes `π`. By `exists_pow_eq_of_ne_one` every element of `S.normCharacters` is a power of `η₀`, so all of them fix `π`. Clause (W3b) then makes `Ch k π` the Galois orbit `galoisOrbit τ₁`, and `norm_scalarCharacter_galoisConjugate` applies.
- `isUnitary_of_isSupercuspidalSupport`: the main result. By `hasScalarCharacter_prod` and the uniqueness of scalar characters on the nonzero irreducible `τ` (`BernsteinProductPositivity.scalarCharacter_eq`), the given central character equals the product of the scalar characters of `Ch k π`. Clause (W1), which says the ranks sum to `k + 1`, makes `Ch k π` nonempty. Then `exists_norm_scalarCharacter_uniform` and `isUnitary_of_norm_prod` conclude.

## Unitary supports

`isUnitarySupport_iff` compares the two descriptions of a unitary support. Suppose `localSupportLattice K s = includeUnitary K a`. The coefficient of the left side at the basis element of a class of `s` is its multiplicity (`supportLattice_apply`), which is positive. `includeUnitary` pushes coefficients forward along the inclusion of the unitary basis, so it vanishes outside the unitary classes (`Finsupp.mapDomain_of_notMem_range`). Hence each class of `s` is unitary. Conversely, if every class is unitary, the multiset of unitary data built from `s` has lattice element `a`, and `includeUnitary_unitarySupportLattice` identifies `includeUnitary K a` with `localSupportLattice K s`.
