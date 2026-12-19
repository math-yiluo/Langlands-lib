# Local candidate existence for Henniart's construction

The theorem `Langlands.Henniart.candidateExistence` (module
`Langlands.Correspondence.HenniartCandidateExistenceProof`) proves

```lean
CandidateExistenceStatement.{uK, uW, uV, uE, uQ}
```

from module `Langlands.Correspondence.HenniartStableMapStatement`, with no
hypotheses. The field universe `uK`, the Weil-carrier universe `uW`, the
supercuspidal-carrier universe `uV`, the local-constant universe `uE` and the
quotient universe `uQ` are independent. The theorem covers every prime `p`,
every `p`-adic field `K` and every homomorphism from the absolute Galois group
of `K` to a finite group. The axioms reported for the theorem are `propext`,
`Classical.choice` and `Quot.sound`.
[Statement and registered sources](HenniartStableMapStatement.md)

The source is G. Henniart, *Une preuve simple des conjectures de Langlands pour
GL(n) sur un corps p-adique*, Invent. Math. 139 (2000), registered as
`henniart-2000-simple-proof`: Théorème 3.1 (printed p. 448) with §§3.7–3.8
(printed p. 451).

## The proof

The proof is one application of `Langlands.Henniart.candidateExistenceRestrictedCyclic`
(module `Langlands.Correspondence.HenniartCandidateExistenceRestrictedCyclicProof`),
of type `CandidateExistenceRestrictedCyclicStatement`, at levels
`{uK, uW, uV, 0, uE, uQ}`. The global universe `uP` of its six premises is set to
`0`; it does not occur in the conclusion. The six premises are supplied as follows.

1. **Harris's Theorem 1.2 with multiplicity**,
   `GaloisRepresentation.Harris1998Theorem12CuspidalMultiplicityStatement.{0, 0, 0}`.
   `GaloisRepresentation.harris1998Multiplicity_of_evenGeometric.{0, 0, 0}` (module
   `Langlands.Galois.HarrisEvenGeometricMultiplicityStatement`) derives it from the
   geometric endpoint for CM fields in universe `0` and
   `GaloisRepresentation.galoisSemisimplification.{0, 0, 0}` (module
   `Langlands.Galois.GaloisSemisimplificationProof`): it twists the endpoint's
   representation by a power of the cyclotomic character and takes a
   semisimplification. The endpoint,
   `Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.HarrisEvenGeometricMultiplicityUniverseZeroStatement.{0, 0}`,
   is `harrisEvenGeometricMultiplicityPurityAssembly.{0, 0}` (module
   `Langlands.Shimura.PEL.RightFrame.HarrisEvenGeometricMultiplicityPurityAssemblyProof`)
   applied to three theorems, which follow Clozel (1991), the proof of Théorème 5.3
   and §5.3, with Kottwitz (1992):
   - `Shimura.FiniteUnitary.harrisEvenOnePlaceDatum` (module
     `Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatum`), the one-place division
     datum for the CM composite (Clozel 1991, Proposition 2.3): a division algebra
     with an involution of the second kind, divided at the two places above a
     prescribed split place and quasi-split at the other finite places;
   - `clozelAutomorphicOccurrenceEveryDatum` (module
     `Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicOccurrenceEveryDatum`),
     Clozel's transfer as a cohomological automorphic finite part on every datum;
   - `harrisCohomologicalTransferGaloisEveryDatum.{0}` (module
     `Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferGaloisEveryDatumProof`),
     the Galois representation of such a transfer on every datum.
2. **Restricted regular cyclic induction**,
   `Automorphic.Unramified.RestrictedCyclicRegularInductionStatement.{0, 0, 0, 0}`:
   `TraceFormula.restrictedCyclicRegularInduction_of_nonsplitPlaces.{0, 0, 0, 0}`
   (module `Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesStatement`)
   applied to `TraceFormula.cyclicRegularInductionAtNonsplitPlaces.{0, 0, 0, 0}`
   (module `Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesProof`).
3. **Restricted stable descent**: `Automorphic.Unramified.restrictedCyclicStableDescent`
   (module `Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentProof`).
4. **Restricted weak base change of supercuspidal components**:
   `Automorphic.Unramified.restrictedCyclicWeakBaseChangeSupercuspidal_by_pairOrders`
   (module `Langlands.Automorphic.Unramified.CyclicSupercuspidalDescentPairOrders`).
5. **The restricted tower comparison of Hecke components**:
   `Automorphic.Unramified.restrictedTowerBaseChangeHeckeComponent` (module
   `Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentProof`).
6. **Restricted weak base change at a complex place**:
   `Automorphic.Unramified.restrictedCyclicWeakBaseChangeComplexPlace` (module
   `Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeComplexPlaceProof`).

Premises 3–6 are used at levels `{0, 0, 0, 0}`.

Inside `candidateExistenceRestrictedCyclic`, these premises give the spaced
exact-stabilizer form of Harris (1998), Proposition 4.8. The single-field
construction then gives a candidate at supercuspidal carrier universe `0`, and
`Correspondence.LatticeMap.carrierPostcompose` moves it to carrier universe `uV`.
[Candidate existence from restricted cyclic transfer and geometry](HenniartCandidateExistenceRestrictedCyclicProof.md)
