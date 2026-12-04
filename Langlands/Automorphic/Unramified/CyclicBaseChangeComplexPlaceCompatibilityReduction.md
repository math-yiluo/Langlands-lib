# Cyclic weak base change at complex places from six inputs

The module `Langlands.Automorphic.Unramified.CyclicBaseChangeComplexPlaceCompatibilityReduction`
proves one public theorem, `cyclicBaseChangeComplexPlaceCompatibilityReduction`, whose
conclusion is `CyclicBaseChangeComplexPlaceCompatibilityStatement.{uF, uE, uV, uW}`
([statement and sources](CyclicBaseChangeComplexPlaceCompatibilityStatement.md)): for a CM
field `F`, a cyclic Galois extension `E/F` of any degree, a cuspidal realization `S` over `F`
with unitary central character and unitary isobaric data `D` over `E` that are a weak base
change of the singleton of `S`, a list is a parameter of the singleton at a complex place `v`
exactly when its transport is a parameter of `D` at a place `w` above `v`.

## The hypotheses

The theorem takes seven hypotheses, six statements of the Library with one of them used over
both fields:

1. `PairFamilyArchimedeanGammaOrderStatement.{uF, uE, uV, uW, 0, 0}` (module
   `Langlands.Automorphic.Unramified.PairFamilyArchimedeanGammaOrderStatement`): cofinite
   matching of the Euler factors of a family of twisted pairs over `F` with a family of pairs
   over `E` gives equal sums of the orders of their archimedean gamma factors.
2. `IsobaricWeakBaseChangeHeckePairMatchingStatement.{uF, uE, uV, uW, 0, uV, uW}` (module
   `Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeHeckePairMatchingStatement`): the
   pairs `(S ⊗ κ^j, μ)`, `j < [E : F]`, over `F` and `(Π_i, μ ∘ N_{E/F})` over `E` match
   cofinitely when `⊞ Π_i` is a weak base change of `S` and `κ` has the norm group as kernel.
3. `IsobaricWeakBaseChangeComplexParameterStabilityStatement.{uF, uE, uV, uW}` (module
   `Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeComplexParameterStabilityStatement`):
   the parameters of an isobaric weak base change at the places above a complex place, read
   in the coordinate of that place, agree up to order.
4. `ComplexWeightTwistIsolationStatement.{uF}` (module
   `Langlands.Global.RankinSelberg.ComplexWeightTwistIsolationStatement`): twists of large
   weight at one complex place, and of at least twice that weight at the others, isolate the
   multisets of the `z` and `z̄` exponents at that place.
5. `IsobaricComplexParameterUnlinkedStatement.{uF}` and `.{uE}` (module
   `Langlands.Automorphic.IsobaricComplexParameterUnlinkedStatement`): the parameters of
   unitary isobaric data at complex places contain no linked pair.
6. `ComplexUnlinkedParameterRecoveryStatement` (module
   `Langlands.Representation.Archimedean.ComplexUnlinkedParameterRecoveryStatement`): an
   unlinked list is determined up to order by its two exponent multisets.

The spectral presentations of the pair setups are in the universes `uV` over `F` and `uW` over
`E` of the weak base change relation; the index types of the two families (`Fin [E : F]` and
an enumeration of the constituents of `D`) are in `Type`; the isolation statement is used with
the complex places of `F` as index type. `cyclicBaseChangeComplexPlaceCompatibility` (module
`Langlands.Automorphic.Unramified.CyclicBaseChangeComplexPlaceCompatibilityProof`) supplies all
seven hypotheses.

## Proof

The argument is that of `restrictedCyclicBaseChangeComplexPlaceCompatibilityReduction` (module
`Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionProof`),
which never uses its finite place, the places above it or the supercuspidal hypotheses. The
auxiliary lemmas of that module are private there and are repeated here, also as private
lemmas. The only change concerns the degree: `ℓ = [E : F]` is positive by
`Module.finrank_pos`, since `E` is a finite-dimensional nonzero `F`-vector space, and nothing
else about `ℓ` is used.

*Parameters.* `F` is CM, hence totally complex, and so is `E`
(`NumberField.isTotallyComplex_of_algebra`). Choose a complex parameter list of `S` at every
complex place of `F` by `cuspidalArchimedeanParameterExistenceTC`. Over `E`, enumerate the
multiset of constituents of `D` as a list, keeping repetitions, choose a cuspidal
representative of each entry and its parameters by the same theorem; their concatenation at a
place of `E` is an aggregate parameter of `D` there.

*Norm-kernel character.* `HeckeCharacter.cyclicNormKernelCharacter` gives a Hecke character `κ`
of `F` whose kernel is the image of the idele-class norm. At a complex place of `F` each place
above has local degree one, so the local norm sends the embedded unit back to itself;
compatibility of the idele norm with the inclusion of one place makes `κ` trivial on the units
at each infinite place, and decomposing an infinite idele into such inclusions shows that every
power `κ^j` is trivial at infinity.

*Twists of large weight.* Fix the complex place `v` and a bound `N`. Give the selected embedding
at `v` the value `N` and the selected embedding at every other complex place the value `2N`,
with opposite values at the conjugate embeddings. `cmUnramifiedInfinityRealization` realizes a
multiple `m ≥ 1` of this anticyclotomic infinity type by a Hecke character `μ`. On `ℂˣ`,
`z^p z̄^(-p) = (z / |z|)^(2p)`, so `μ` has at each complex place `u` the parameter of exponent
`0` and weight `2mN` at `v` and `4mN` elsewhere. The norm pullback `μ ∘ N_{E/F}` has at each
place `w'` above `u` the parameter `normParameter u w' (d u)`
(`hasComplexPlaceParameter_comp_ideleClassNorm`), where `d u` is that of `μ`.

*Pair setups and gamma orders.* Pair `S` with the rank-one realization of `μ`, and each
constituent of `D` with the rank-one realization of `μ ∘ N_{E/F}`, with cuspidal contragredients
(`cuspidalContragredientExistence`), irreducible admissible presentations and the standard
global additive character with its local data. `exists_engineInputs_tc` and
`cuspidalPairGlobalFunctionalEquationTC` give the engine inputs. Hypothesis 2 matches the `ℓ`
copies of the lower pair twisted by `κ^j` with the upper family, and hypothesis 1, with
`κ^j` trivial at infinity, equates `ℓ` times the order of the lower archimedean gamma factor
with the sum of the upper ones at every `s`.

*Reading the gamma factors.* `complexPlaceContragredientParameterReduction`, applied to the
proved `complexPlaceParameterIrreducible` and `complexStandardPairingParameter`, identifies the
dual parameter lists with the inverse character data up to order, and `complexPairLFactor_perm`
makes the order immaterial. The archimedean epsilon factor is entire and nowhere zero, so the
order of a gamma factor is the sum over complex places of the orders of
`complexTwistGammaQuotient`. This quotient is multiplicative under concatenation of parameter
lists and unchanged when the list and the twisting character are conjugated together, because
the complex gamma blocks depend on the absolute value of the weight.

*Isolation.* The sum of the archimedean local degrees shows that `ℓ` places of `E` lie above
each complex place of `F`; enumerating these fibres indexes all complex places of `E`.
Reindexing the upper sum over the fibres and reading each upper parameter and the norm pullback
in the lower coordinate, hypothesis 4 applies to the families `ℓ` copies of the lower list at
`u` and the concatenation of the transported aggregate lists of `D` over `u`. It gives
permutations of the `z` exponents and of the `z̄` exponents at `v`.

*Cancelling the degree.* Fix `w` above `v`. By hypothesis 3 every transported aggregate list
over `v` is a permutation of the transported list at `w`. Both exponent comparisons then
concern `ℓ` copies of two lists; in multisets, `nsmul_right_injective` with `ℓ ≠ 0` cancels the
factor `ℓ`.

*Recovery.* The unitary central character makes `S` unitarizable
(`isUnitarizable_of_hasUnitaryCentralCharacter`), so its singleton is unitary
(`IsobaricData.isUnitary_ofCuspidal`). Hypothesis 5 over `F` and over `E` makes the lower list
and the aggregate list of `D` at `w` unlinked, and transport preserves unlinkedness: in the
conjugate case it exchanges the `z` and `z̄` exponents. Hypothesis 6 gives a permutation between
the lower list and the transported list at `w`.

*Both directions.* For a given lower parameter, uniqueness of the cuspidal parameter up to
order (`PositiveRankCuspidalClass.complexPlaceParameters_perm`, through
`IsobaricData.hasComplexPlaceParameter_ofCuspidal`) compares it with the chosen lower list;
transport commutes with permutations and is an involution
(`complexPlaceParameterTransport_involutive`), which gives the upper parameter. Conversely,
hypothesis 3 at `w` with itself compares a given upper parameter with the chosen one after
transport, and involutivity with the recovered permutation gives the lower parameter.

## Provenance

The route replaces the comparison of trace formulas in Arthur and Clozel, *Simple Algebras, Base
Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 3, Theorem 5.1 (printed
pp. 212–213), at the complex places by a comparison of archimedean gamma factors of twists by
Hecke characters, in the manner of the comparison of gamma factors by twists in Henniart–Herb,
*Automorphic induction for `GL(n)` (over local non-archimedean fields)*, Duke Math. J. 78
(1995), Lemma 8.13 and §§8.14–8.16 (printed pp. 179–183). The recovery of a parameter from its
exponents uses the linked characters of Tadić, *`GL(n, ℂ)^` and `GL(n, ℝ)^`*, Contemporary
Mathematics 489 (2009), §3.
