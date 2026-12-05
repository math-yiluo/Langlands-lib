# Finite-image compatibility from seven global inputs, with unitary support comparison: proof

The module
`Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeLocallyUnstableSupportReductionProof`
proves
`Langlands.Henniart.CandidateFiniteImageBaseChangeLocallyUnstableSupportReductionStatement.{uK, uW, uV, uP}`
(module
`Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeLocallyUnstableSupportReductionStatement`,
whose page describes the seven inputs and the conclusion) as
`Langlands.Henniart.candidateFiniteImageBaseChangeLocallyUnstableSupportReduction`. The
theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## The proof

The private theorem `certifiedCandidatePairCompatibility_of_locallyUnstableSupportInputs`
proves `CertifiedCandidatePairCompatibilityStatement.{uK, uW, uV}` (module
`Langlands.Correspondence.HenniartCandidatePairBaseChangeStatement`) from the seven
inputs and from the following Library theorems:
`Langlands.LocalFactor.CommonClosure.exists_finiteGalois_pairedFactoring`,
`Langlands.Global.henniartCyclicCommonBaseRealizationAuxiliary`,
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.localRelativeWeilMapTower`,
`Langlands.Global.harrisDatumCharacterRealizationExactStabilizerSpaced` and
`Langlands.Global.harrisDatumCharacterRealizationJointClosureSpaced`. The theorem
`candidateFiniteImageBaseChangeLocallyUnstableSupportReduction` then applies
`Langlands.Henniart.candidatePairFiniteImageReduction` (module
`Langlands.Correspondence.HenniartCandidatePairFiniteImageReductionProof`), the local
evaluation of stable images. The global step runs as follows.

1. **Bounds.** For finite quotients `qF` over `S.base` and `qE` over `S.top`, the
   paired factoring bound gives a finite Galois extension `B` of `S.base` whose Weil
   group lies in both factoring kernel closures. The private lemma
   `exists_upperBound_comap` gives a finite Galois extension `C` of `S.top` whose Weil
   group is the preimage of that of `B`.
2. **Common CM families.** `henniartCyclicCommonBaseRealizationAuxiliary` gives CM
   fields `F ⊆ E` with `[E : F] = [S.top : S.base]`, places `v`, `w` whose completions
   are identified with `S.base` and `S.top` in a compatible square, even real degree
   for `F`, and one cyclic local model `T` of `S.top` over `S.base`. For each
   extension `K'` of `S.base` inside `B`, the lower family gives a paired
   configuration with CM inducing field `D` and normal closure `Lg`. It also
   identifies the completion of `E` at the place above the auxiliary place `Ps.v`
   with `T` in a compatible square, and gives
   `Nonempty (E →ₐ[F] D) ∨ ¬ T ≤ K'`. The upper family gives the same
   configurations over `E` for the extensions of `S.top` inside `C`.
3. **Overfield and candidate maps.** `Langlands.ClassFieldTheory.Global.towerFamilyGaloisOverfield` gives a Galois
   extension `L` of `F` that contains the lower normal closures `Lg` and the upper
   inducing fields. The arithmetic class family comes from the local relative class
   formations and the global fundamental class. Input 3 with `Langlands.Global.PoleComparison.relativePolePairing`
   gives the pole comparison maps of `F` and `E`, and input 4 gives the two
   composite maps at `S.base` and `S.top`, with Henniart's properties.
4. **Lower generators.** For each lower configuration and each generator,
   `Langlands.Global.exists_regularHeckeInduction_datum_at_with_jointClosure` (with input 1 and the
   joint-closure realization) gives a spaced exact-stabilizer datum whose auxiliary
   Weil character has exact stabilizer after restriction to the Galois closure of
   `K'T/S.base`. It also gives the Hecke character `ξ` of `D` and a cuspidal class `π`
   weakly induced from `ξ`. The alternative of input 7 holds for every norm-kernel
   character `η`:
   - if there is an `F`-embedding `E → D`, the private lemma
     `inclusion_in_tower_of_embedding` gives the containment of `E` in `D` inside `L`,
     because `E/F` is normal;
   - if `T` is not contained in `K'`,
     `Langlands.Global.henniartAuxiliaryLocalNonstability` (with input 2) gives the
     non-stability at `Ps.v` for every representative of `π`. It combines the norm-kernel
     comparison through the completion square, the joint-closure Mackey obstruction and
     the injective pole comparison.

   Input 7 then gives the constituents over `E`, and
   `Langlands.Henniart.Numerical.exists_candidatePairCompatibleSubmodule_inducedTC_of_transfer_of_unitarySupport`
   (module `Langlands.Correspondence.HenniartCyclicComparisonAssemblyDatumUnitarySupportTC`,
   with inputs 2 and 6 and the twist equivariance that input 5 gives through
   `Langlands.Henniart.certifiedCyclicBaseChangeTwistEquivariance`) places the generator
   in the submodule of compatible candidate pairs. Input 6 enters there, at the
   comparison of the local supports of the witnessed generators (see below).
5. **Upper generators.** For each upper configuration,
   `Langlands.Global.exists_regularHeckeInduction_datum_at` (with input 1 and the
   exact-stabilizer realization) and
   `Langlands.Henniart.Numerical.exists_weilImage_realizeExact_monomialTC` place the generator in
   the transported Weil image of `E`.
6. **Compatibility.**
   `Langlands.LocalFactor.CommonClosure.realizeExact_includeUnitary_mem_of_induced` reduces the
   coverage of the two finite factoring spans to these induced generators.
   `Langlands.Henniart.Numerical.isCandidatePairBaseChangeCompatible_of_exact_cover`
   then gives the compatible candidate pair.

## Where input 6 is used

The sixth input is used once, in
`Langlands.VirtualRepresentation.RelativeGlobal.exists_witnessedGenerators_cyclicComparisonTC_of_unitarySupport`
(module `Langlands.Global.Arithmetic.HenniartWitnessedCyclicComparisonUnitarySupportTC`),
which the assembly theorem of step 4 calls. There the lower support `sF` and the upper
support assembled from the witnessed generators have lattice elements given as images
under `PadicSupercuspidal.includeUnitary`, so both are unitary supports. The base field `F`
of the common CM families is totally complex, so every infinite place of `E` is
unramified over `F`. With the unitarity of the two isobaric data and the weak base change,
which are in scope there as for the strong support statement, input 6 gives the lattice
comparison of the two supports. Input 6 also requires the local map `Ch` to be a weak
cyclic base change; the conclusion assumes this of `Ch`
(`CertifiedCandidatePairCompatibilityStatement` binds `IsWeakCyclicBaseChange S Ch`), and
the proof passes it through the assembly theorem to that call. Apart from this, the proof is that of
`Langlands.Henniart.candidateFiniteImageBaseChangeLocallyUnstableReduction` (module
`Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeLocallyUnstableReduction`),
whose two private lemmas the module repeats.

## Origin

The implication is not a statement of the literature. The common-base and stable-image
steps follow Henniart (2000), §§3.3–3.8 and 4.1–4.4. The auxiliary condition at `Ps.v`
uses the exact-stabilizer argument of Harris (1998), proof of Lemma 4.7 around (4.12),
with the Galois closure of `K'/K` replaced by that of `K'T/K`. The passage from the
local obstruction to the automorphic twist uses the associated pairs and the pole
pairing of Henniart (2000), §§2.2 and 2.8.

## Universes

`uK` is the universe of the local fields, `uW` that of the Weil representation
carriers, `uV` that of the local automorphic carriers, and `uP` that of the global
presentations. They are independent, and `uP` does not occur in the conclusion. The
number fields of the inputs are in universe `0`.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field, n < p*,
  Invent. Math. 134 (1998), 177–210: §4, printed pp. 200–205, Proposition 4.8 and the
  proof of Lemma 4.7 around (4.12), printed p. 204. Registered
  `harris-1998-local-langlands`, SHA-256
  `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
  p-adique*, Invent. Math. 139 (2000), 439–455: §2.2, printed p. 444; Théorème 2.4,
  printed p. 445; Lemme 2.8, printed pp. 447–448; §§3.3–3.8, printed pp. 449–451;
  §§4.1–4.4, printed pp. 452–453. Registered `henniart-2000-simple-proof`, SHA-256
  `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
- For inputs 1, 5 and 6, see the page of the statement.
