# Finite-image compatibility of the Henniart candidate with cyclic base change

The theorem `candidateFiniteImageBaseChangeCompatibilityReduction` deduces
compatibility on finite-image classes from candidate existence for every weak
cyclic base change whose action on supercuspidals is certified by σ-lifts for
each nonidentity Galois element.

The proof obtains geometric multiplicity by applying
`harrisEvenGeometricMultiplicityPurityAssembly` with both representation
universes zero. The three inputs are the one-place datum
`Shimura.FiniteUnitary.harrisEvenOnePlaceDatum`, automorphic occurrence
`clozelAutomorphicOccurrenceEveryDatum` and the Galois representation
of a cohomological transfer `harrisCohomologicalTransferGaloisEveryDatum`
in universe zero. The normalization in
`GaloisRepresentation.harris1998Multiplicity_of_evenGeometric`, together with
`GaloisRepresentation.galoisSemisimplification`, gives Harris's Theorem 1.2
with multiplicity in the form needed for the finite-image reduction.

The theorem `TraceFormula.cyclicRegularInductionAtNonsplitPlaces` supplies
cyclic induction at two nonsplit places. Its restriction by
`TraceFormula.restrictedCyclicRegularInduction_of_nonsplitPlaces` supplies the
second input of `candidateFiniteImageBaseChangeRestrictedInputsReduction`.
Applying that reduction gives the claim with independent local-field,
Weil-carrier and automorphic-carrier universes.
