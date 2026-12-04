# The norm-kernel twists in a unitary cuspidal descent fibre

The module `Langlands.Automorphic.Unramified.CyclicCuspidalDescentFibre` describes the
cuspidal classes over `F` with a given weak base change, once one unitary cuspidal descent of
a unitary cusp is known. Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula* (1989), Theorem III.3.1, printed p. 201, compares two cuspidal
classes with a common weak lift; Theorem III.4.2(d), printed p. 202, describes the descent
fibre for a prime cyclic extension. The results here hold for a finite Galois extension
`E/F` of number fields with cyclic Galois group, without a prime-degree hypothesis, both
adele quotients compact, `F` in a universe `uF` and `E` in a universe `uE`.

## Results

Both theorems take the pair multiplicity formula for number fields in `Type`,
`CyclicWeakBaseChangePairMultiplicityUniverseZeroStatement.{uV, uW}`, as an argument
(`cyclicWeakBaseChangePairMultiplicityUniverseZero` proves it), cuspidal realizations `S`
over `F` and `T` over `E` of the same index `r`, both with unitary central character, and the
hypothesis that the class of `T` is a weak base change of the class of `S`.

- `eq_one_of_weakBaseChangeSelfTwist`: a Hecke character `χ` of `F` trivial on the norms from
  `E`, such that the class of `S` is its own twist by `χ`, is trivial.
- `weakBaseChange_iff_existsUnique_normKernelTwist`: let `κ` be a Hecke character of `F` whose
  kernel is the group of norms from `E`. A cuspidal class `c` over `F` has the class of `T` as
  a weak base change if and only if there is exactly one `i : Fin [E : F]` such that `c` is
  the twist of the class of `S` by `κ ^ i`.

## Proofs

`eq_one_of_weakBaseChangeSelfTwist` applies the singleton case of the constituent pair count
of Lemma III.4.3, printed p. 204, through `CyclicStableDescentReduction.eq_one_of_selfTwist`.
The pair formula in the premise has its number fields in `Type`, so the proof transports the
extension to that universe. A basis over `ℚ` embeds a number field into `ℚ^n`, so it is
small in `Type`, and `Shrink` gives copies `F₀`, `E₀` in `Type` with ring isomorphisms
`F₀ ≃+* F` and `E₀ ≃+* E`. `E₀` is an `F₀`-algebra through them, Galois
(`IsGalois.of_equiv_equiv`) with cyclic Galois group
(`Langlands.LocalClassField.FiniteArtinTransport.galoisEquiv`), and both adele quotients are
compact (`adeleQuotientCompact`). The realizations are pulled back along the two
isomorphisms (`arithmeticComap`). The pullbacks keep the unitary central character
(`arithmeticComapUnitaryCentralCharacter`). The commuting square of fields reindexes the two
attached spectral systems (`SpectralSystem.IsArithmeticWeakBaseChangeOf.reindex_of_comm`,
`cuspidalSpectralArithmeticComap`), which keeps the weak base change. The determinant
self-twist goes to a self-twist by the pullback of `χ` (`cuspidalDeterminantTwistArithmeticComap`),
and the naturality of the idele-class norm (`ideleClassNorm_equiv`) carries norm-triviality to
this pullback. The singleton comparison makes the pullback trivial, and the injectivity of
pullback of characters (`HeckeCharacter.comapEquiv`) gives `χ = 1`.

`weakBaseChange_iff_existsUnique_normKernelTwist`:

- *Backward.* A twist of the class of `S` by `κ ^ i` keeps the weak base change
  (`cuspidalWeakBaseChangeNormTwist`), since `κ ^ i` is trivial on the norms
  (`CyclicStableDescentReduction.isTrivialOnNorm_pow`).
- *Forward, existence.* The two weak base changes to the class of `T` give spectral systems
  of the class of `S` and of `c` with the same residue-degree powers at almost all places
  (`CyclicStableDescentReduction.exists_sameResidueDegreePowers`). Theorem III.3.1
  (`cyclicCuspidalFiber`) gives a character `χ` trivial on the norms with `c` the twist of the
  class of `S` by `χ`. By `HeckeCharacter.cyclicNormKernelCharacter`, `κ` has order `[E : F]`
  and `χ = κ ^ i` for some `i < [E : F]`.
- *Forward, uniqueness.* If `c` is also the twist by `κ ^ j`, then the class of `S` is its own
  twist by `κ ^ j (κ ^ i)⁻¹`, which is trivial on the norms
  (`CyclicStableDescentReduction.isTrivialOnNorm_mul_inv`). By
  `eq_one_of_weakBaseChangeSelfTwist` this character is trivial, so `κ ^ j = κ ^ i`, and as
  `κ` has order `[E : F]`, `j = i` (`pow_injOn_Iio_orderOf`).

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula*, Annals of Mathematics Studies 120 (1989), retained source
`arthur-clozel-1989-base-change`: Theorem III.3.1, printed p. 201; Theorem III.4.2(d),
printed p. 202; Lemma III.4.3, printed p. 204.
