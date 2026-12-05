# Local integrability of the characters of `det⁻¹(N)` from the Lie algebra assertions

The module `Langlands.BaseChange.SubgroupCharacter.DeterminantPreimageCharacterReduction`
proves the Library's `DeterminantPreimageCharacterLocalIntegrabilityStatement` (module
`Langlands.BaseChange.DeterminantPreimageCharacterLocalIntegrabilityStatement`) from two
assertions about Lie algebras: Fourier regularity and conic finiteness for the distributions on a
finite-dimensional semisimple algebra invariant under an open subgroup of finite index of its
units containing the commutator subgroup.

## Closure of conjugacy classes

`exists_semisimple_mem_closure_determinantPreimageConjugates F n N hN x`: let `F` be a
nonarchimedean local field of characteristic zero, `n : ℕ`, `N` an open subgroup of `Fˣ` (`hN`)
of finite index, and `x ∈ det⁻¹(N) ⊆ GL_n(F)`. Then the closure in `det⁻¹(N)` of the conjugacy
class `{a x a⁻¹ : a ∈ det⁻¹(N)}` contains an element `y` such that the operator
`unitConjugationAlgEquiv y` (`X ↦ y X y⁻¹`, module
`Langlands.BaseChange.SubgroupCharacter.SubgroupCompactTraceLocalization`) of `M_n(F)` is
semisimple.

Proof. The Library's `twistedSemisimpleOrbitClosure`, for the identity automorphism of `F`, gives
`ε` in the closure of the `GL_n(F)`-conjugacy class of `x` with `X ↦ ε X ε⁻¹` semisimple. With
coset representatives `c_q` of the finitely many cosets of `det⁻¹(N)` in `GL_n(F)`, the
`GL_n(F)`-conjugacy class of `x` lies in the finite union of the sets `c_q S c_q⁻¹`, where `S` is
the `det⁻¹(N)`-conjugacy class of `x`. The closure of a finite union is the union of the closures,
so `ε = c z c⁻¹` for some representative `c` and some `z` in the closure of `S` in `GL_n(F)`. As
`det⁻¹(N)` is closed, `z` lies in the closure of `S` in `det⁻¹(N)`. Finally `X ↦ z X z⁻¹` is the
conjugate of `X ↦ ε X ε⁻¹` by the linear automorphism `X ↦ c⁻¹ X c`, so it is semisimple
(`LinearEquiv.isSemisimple_iff`).

## The reduction

`DeterminantPreimageCharacterFromLieStatement.{u, uV}` is the implication
`LieAlgebraSubgroupFourierRegularityStatement.{u, u} →
LocalAlgebraSubgroupCharacteristicConicFinitenessStatement.{u, u} →
DeterminantPreimageCharacterLocalIntegrabilityStatement.{u, uV}`. The two hypotheses are from the
modules `Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierRegularityStatement` and
`Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCharacteristicConicFinitenessStatement`.

The conclusion covers every rank, including `n = 0`, and places the field and the representation
space in independent universes `u` and `uV`.

`determinantPreimageCharacterFromLie` proves it.

1. `subgroupDescendedDensityFromFourier` (module
   `Langlands.BaseChange.SubgroupCharacter.SubgroupDescendedDensityFromFourier`) turns the two
   hypotheses into the local density at zero of the descended character distributions, and
   `subgroupSemisimpleDensityFromDescent` (module
   `Langlands.BaseChange.SubgroupCharacter.SubgroupSemisimpleDensityRecovery`) into a local
   character density near every semisimple point. Both apply to `K = det⁻¹(N)`: it is open, of
   finite index because `N` is, and it contains the commutator subgroup of `GL_n(F)` because the
   determinant takes values in the commutative group `Fˣ`.
2. The Library's `exists_characterFunction_of_conjugacyClosure` (module
   `Langlands.BaseChange.TwistedCharacter.LocalCharacterDensity`), with the semisimple elements
   and the closure lemma above, gives a function `Ξ` on `det⁻¹(N)` representing the character for
   every Haar measure (`IsCharacterFunction`).
3. The set of elements of `det⁻¹(N)` regular semisimple in `GL_n(F)` is open (the Library's
   `isOpen_regularSemisimple`). At each of its points `determinantPreimageRegularValues` (module
   `Langlands.BaseChange.SubgroupCharacter.DeterminantPreimageRegularValues`) gives a character
   value. The Library's `Distribution.regularValuesDensity` then replaces `Ξ` by a representing
   function that is locally constant near every such point.

## Origin

Theorem 16.3 (printed p. 75) of Harish-Chandra, *Admissible invariant distributions on
reductive p-adic groups*, with notes by S. DeBacker and P. J. Sally, Jr., University Lecture
Series 16, AMS, 1999, establishes local summability and regular-set local constancy of
characters for the rational points of a connected reductive group.
[Harish-Chandra, Theorem 16.3](https://doi.org/10.1090/ulect/016)

The passage from the Lie algebra to the group through semisimple descent follows the method
of Clozel, *Characters of non-connected, reductive p-adic groups*, Canad. J. Math. 39 (1987),
§3. The conjugacy-closure argument and the regular-value construction adapt the Library's
`GL_n` results to the open subgroup `det⁻¹(N)`.
[Clozel, §3](https://doi.org/10.4153/CJM-1987-008-3)
