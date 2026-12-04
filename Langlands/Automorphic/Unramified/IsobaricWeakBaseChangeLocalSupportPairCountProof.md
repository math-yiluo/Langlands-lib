# Pair count of local supercuspidal supports under isobaric weak base change

The theorem `isobaricWeakBaseChangeLocalSupportPairCount` proves
`IsobaricWeakBaseChangeLocalSupportPairCountStatement` at all six universe
parameters. Let `E/F` be a cyclic extension of number fields with compact
adèle quotients. Let `A`, `B` be unitary isobaric data over `F` with unitary
weak base changes `C`, `D` over `E`. Let `v` be a finite place of `F` with a
unique place `w` above it. Let `sA`, `sB`, `sC`, `sD` be local supercuspidal
supports of `A`, `B` at `v` and of `C`, `D` at `w`, over p-adic fields `KF`,
`KE` identified with the completions by `αF`, `αE`, all consisting of
unitary classes. Let `κ` be a Hecke character of `F` with kernel the norm
group of `E`, and `χ i` the local component of `κ^i` at `v`, read on `KF`
through `αF`. Then

`∑_{i < [E:F]} #{(x, y) ∈ sA × sB : x ⊗ (χ i ∘ det) = y} = #{(x', y') ∈ sC × sD : x' = y'}`,

with pairs counted with multiplicity.

The theorem applies `localSupportPairCount_weakBaseChange` to the Euler
matching theorem `isobaricWeakBaseChangePairMatching`, with the presentation
universes of the weak base changes and all index types `Fin k` in `Type 0`.
The engine inputs on both fields come from
`AutomorphicTwistSetup.hasEngineInputs_of_globalEquation` with
`cuspidalPairGlobalFunctionalEquation`.

## Proof of `localSupportPairCount_weakBaseChange`

The global part follows the proof of the local constituent comparison
`countLocalConstituentPairs_weakBaseChange` (module
`IsobaricFiniteLocalPairComparison`). Only the computation of the local
gamma orders changes.

1. The powers `η i = κ^i` have finite order, since `κ` is trivial on norms
   (`HeckeCharacter.IsTrivialOnNorm.hasFiniteOrder`). So their local
   components are unitary (`HeckeCharacter.HasFiniteOrder.isUnitary`). The
   character `χ i` is the local component of `η i` read through `αF`, by the
   definition of `ConductorTransport.quasicharacter`.

2. `PairedCuspidalPresentation.exists_of_attached` enumerates the
   constituents of `A`, `B`, `C`, `D` by families `X`, `Y`, `U`, `V` of paired
   cuspidal presentations. The pair setups over `F` are
   `(X a).pairSetup (Y b).dual`, and over `E` they are
   `(U c).pairSetup (V d).dual`. The contragredient families are weak base
   changes of each other (`dualFamily_isWeakBaseChangeOf`). The Euler matching
   theorem gives the matching of the lower family, twisted by the `η i`, with
   the upper family. `pairRankFamilyGammaOrder`, applied to the setups
   `AutomorphicTwistSetup.initialTwist`, equates at `s = 0` the sum over
   `(a, b, i)` of the orders of the local gamma factors at `v` with the sum
   over `(c, d)` and over the places above `v` of the orders at those places.
   Uniqueness of `w` reduces the place sum to `w`.

3. `exists_localSupports_of_classData` splits a local support of
   `classData X` as a sum `∑_a t a` of supports of local components attached
   to the members `X a`, in the order of the family. The support predicate
   `HasLocalSupercuspidalSupport` provides an enumeration of the constituents
   of the isobaric datum with local components and supports.
   `Combinatorics.exists_equiv_of_ofFn_multiset_eq` matches this enumeration
   with the family. The attached local component of a constituent depends
   only on the constituent (`exists_localSupport_of_eq`).

4. For each lower pair, `PairedCuspidalPresentation.localPairGammaOrder_support`
   (module `PairedSupportGammaOrder`) gives the order of the local gamma
   factor at `v` as the number of pairs of `tA a × tB b` that agree after
   twisting the first entry by `χ i`. For each upper pair it gives, with the
   trivial character, the number of agreeing pairs of `tC c × tD d`
   (`supercuspidalTwist_one`). All classes are unitary
   (`IsUnitarySupport.isUnitarizable`), and the `χ i` have absolute value one.

5. The pair count is additive in both arguments: `multiset_map_finsetSum`,
   `sum_map_count_finsetSum` and `sum_map_count_map_finsetSum` expand the
   counts of `∑_a tA a` against `∑_b tB b` into sums over `(a, b)`. Comparing
   with the integer equality of step 2, after reordering the finite sums,
   gives the statement.
