# Proof: finite-image compatibility from two restricted global inputs

The module
`Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeRestrictedInputsReductionProof`
proves
`Langlands.Henniart.CandidateFiniteImageBaseChangeRestrictedInputsReductionStatement.{uK, uW, uV}`
(module `Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeRestrictedInputsReductionStatement`)
as the theorem `Langlands.Henniart.candidateFiniteImageBaseChangeRestrictedInputsReduction`,
at independent universes `uK` (local fields), `uW` (Weil representation carriers) and
`uV` (local automorphic carriers). It also proves two intermediate reductions. The proofs
are compositions of theorems of the Library; no new mathematics is introduced.

## The two intermediate reductions

Both conclude
`CandidateFiniteImageBaseChangeCompatibilityReductionStatement.{uK, uW, uV}` with the
number fields and global presentations of their inputs in universe `0`. Four inputs of
the underlying reductions are supplied by proved theorems for totally complex bases and
for σ-lifts:

- `associatedSupercuspidalInductionTC` (Henniart (2000), Théorème 2.4),
- `relativeCertifiedPoleComparisonsTC` (Henniart (2000), Corollaire 2.4 and Lemme 2.8),
- `henniartCompositeMapTC` (Henniart (2000), 3.8),
- `BaseChange.sigmaLiftUniqueness` (Henniart–Lemaire (2011), II.2.9, Remarque (2)).

`candidateFiniteImageBaseChangeCompatibilityReduction_of_spacedSupportTransfer` applies
`candidateFiniteImageBaseChangeLocallyUnstableReduction` at presentation universe `0`.
Three inputs remain hypotheses: the spaced exact-stabilizer form of Harris's
Proposition 4.8 (`Global.Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, 0}`),
strong cyclic base change on support
(`Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, 0, 0, 0, 0}`) and the locally unstable
monomial cyclic transfer
(`Global.HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement.{uK, uW, 0}`).

`candidateFiniteImageBaseChangeCompatibilityReduction_of_spacedComparisonTransfer`
applies `candidateFiniteImageBaseChangeLocallyUnstableSupportReduction` in the same way.
Its hypotheses are the spaced Proposition 4.8 and the locally unstable transfer at the
same universes, and in place of strong base change on support, the cyclic base change
comparison for unitary supports
(`Automorphic.IsobaricData.CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, 0, 0, 0, 0}`).

## The main theorem

`candidateFiniteImageBaseChangeRestrictedInputsReduction` introduces the two inputs,
Theorem 1.2 with multiplicity (`hMultiplicity`) and restricted regular cyclic induction
(`hInduction`), and applies
`candidateFiniteImageBaseChangeCompatibilityReduction_of_spacedComparisonTransfer` to
three terms.

1. The spaced Proposition 4.8 is
   `Global.Harris.proposition48RestrictedCyclicReduction.{uK, 0}` applied to its twenty
   inputs. Eighteen are theorems of the Library: the auxiliary rank-one, parity
   normalization and untwist steps, the parameter untwist, the Mackey step and the
   Mackey and parity inheritance, the restricted distinctness and the restricted prime
   and singleton branches, cuspidal spectral rigidity, isobaric invariance,
   `restrictedCyclicStableDescent`, `cyclicWeakInductionSupercuspidal`, the restricted
   supercuspidal descent `restrictedCyclicWeakBaseChangeSupercuspidal_by_pairOrders`, the
   restricted tower comparison of Hecke components
   `restrictedTowerBaseChangeHeckeComponent`, the restricted compatibility at complex
   places `restrictedCyclicWeakBaseChangeComplexPlace` and the complex parameter bridge
   `Automorphic.cuspidalComplexParameterBridgeTC`. The other two are `hMultiplicity` and
   `hInduction`.
2. The unitary support comparison is
   `Automorphic.IsobaricData.cyclicBaseChangeUnitarySupportComparison_of_cuspidalLift.{uK, uV, 0}`
   applied to the cuspidal cyclic base change lift
   `TraceFormula.cuspidalCyclicBaseChangeLiftAnyDegree` and to
   `isobaricWeakBaseChangeLocalSupport`.
3. The locally unstable transfer is
   `Global.henniartMonomialCyclicTransferExactStabilizerLocallyUnstableOfPremises.{uK, uW, 0}`
   applied to `hMultiplicity`, `hInduction`, `restrictedCyclicStableDescent`,
   `restrictedCyclicWeakBaseChangeSupercuspidal_by_pairOrders`,
   `restrictedTowerBaseChangeHeckeComponent` and the restricted split-or-unstable lift
   `restrictedCyclicPrimeIsobaricLiftSplitOrUnstable`.

The restricted theorems in (1) and (3) are used with all their universes `0`.

## Checks

The module compiles with no diagnostics. The main theorem has the universe parameters
`uK`, `uW`, `uV` and depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
