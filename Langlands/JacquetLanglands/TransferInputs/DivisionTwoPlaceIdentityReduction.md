# The two-place character identity from the global comparison (proof of the implication)

Module `Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceIdentityReduction` proves

- `Langlands.JacquetLanglands.divisionTwoPlaceIdentityReduction :
  DivisionTwoPlaceIdentityReductionStatement.{u, uV, uW}`.

The statement is defined in
`Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceIdentityReductionStatement`, and its
page explains it. It is the implication

```
DivisionAlgebraCuspidalProductTraceComparisonStatement →
  GeneralLinearCuspidalTestSpectralExpansionStatement →
  GroupSchemeL2ExactRestrictedTraceFactorizationStatement →
  DivisionAlgebraRelativeHeckeClassFinitenessStatement →
  GeneralLinearCanonicalCuspidalLocalGenericityStatement →
  DivisionTwoPlaceIdentityStatement.{u, uV, uW}
```

These are the cuspidal trace comparison of a division algebra with `GL_n`, the spectral
expansion and strong multiplicity one for the cuspidal `L²([GL_n])`, the exact restricted tensor
product trace factorization, the finiteness of relative Hecke classes and the local genericity of
cuspidal summands. The conclusion is the two-place character identity of Deligne–Kazhdan–Vignéras.

## Proof in this module

Given the five hypotheses, the theorem applies
`TraceFormula.divisionTwoPlaceIdentity_of_inputs` from the module
`Langlands.TraceFormula.TwoPlaceAssembly`. That theorem takes the archimedean trace class
statement `ArchimedeanUnitaryTraceClassStatement.{0, 0}` as a sixth hypothesis. Here it is
supplied by the Library theorem `TraceFormula.archimedeanUnitaryTraceClass`, from
`Langlands.TraceFormula.ArchimedeanUnitaryTraceClassProof`.

## The argument behind `divisionTwoPlaceIdentity_of_inputs`

The argument is that of Deligne–Kazhdan–Vignéras (*Représentations des algèbres centrales
simples p-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984,
§B.1.a–e, and the pointwise product character equation at the opening of §B.1.f), with the
passage from traces to character values by small matching tests as in Badulescu, proof of
Proposition 5.8. Each module named below has a page describing its statements and proofs. The
modules form four layers.

### Reduction to arithmetic local models

- `DivisionTwoPlaceTraceReduction` defines the trace form `HasTwoPlaceTraceIdentity F D r B`
  of the conclusion at one representation `B`, a trace identity on matching tests (the form of
  the comparison at the end of DKV, §B.1.b, printed p. 79). Together with
  `DivisionMatchingIntegralStatement`, it gives the character identity
  (`hasTwoPlaceCharacterIdentity_of_traceIdentityAt`). The passage from the traces to the
  pointwise product character equation (the opening of DKV, §B.1.f, printed p. 81) is in
  `TwoPlaceTraceLocalization`, with `DivisionCharacterLocalization`: small matching tests near
  corresponding regular elements evaluate the character values, as in Badulescu
  (*Correspondance de Jacquet-Langlands pour les corps locaux de caractéristique non nulle*,
  2002), proof of Proposition 5.8, printed p. 734. The module `DivisionCoefficientCutoff`
  implements this localization through a common coefficient cutoff.
  `TwoPlaceSquareIntegrability` derives the square integrability of the split factors from
  genericity and the nonvanishing of their characters on the elliptic set (DKV, §B.1.c, printed
  p. 79), and `TwoPlaceGrouping` groups the terms.
- `DivisionTwoPlaceLocalModel` defines `TwoPlaceLocalModelTraceIdentity`: the trace form at
  every completion `K_v` of a number field `K` and division algebra `D` over `K_v` with
  `K_v ⊗ A ≃ D`, for the irreducible admissible representations of `Dˣ` whose scalars act
  through a character of finite order. Here `A` is a central division algebra over `K` that is
  division at `v` and at one further finite place `w` and split elsewhere.
  `divisionTwoPlaceIdentity_of_localModels` derives `DivisionTwoPlaceIdentityStatement` from it and `DivisionMatchingIntegralStatement`
  in four steps:
  - the reduction to a scalar character of finite order (`divisionTwoPlaceIdentity_of_finiteOrder`
    in `TwoPlaceReduction`, with `CentralCharacterNormalization`, `MatchingTwists` and
    `DegreeOne`);
  - the Library globalization `twoPlaceDivisionGlobalization`;
  - the passage to representations on spaces in `Type` (`exists_small_divisionRepresentation` in
    `LocalGroupChange`, and `TwoPlaceSmallUniverse`);
  - the transport of the identity back from the local model
    (`HasTwoPlaceCharacterIdentity.of_localModel` in `TwoPlaceLocalModelTransport`, with
    `RegularPairChange`).
- `TwoPlaceAssembly` proves `twoPlaceLocalModelTraceIdentity_of_inputs` from the five
  hypotheses, the archimedean character separation (from the trace class statement, through the
  Library theorem `archimedeanUnitaryCharacterSeparation_of_traceClass`) and the trace class
  statement. With `divisionMatchingIntegral` and `divisionTwoPlaceIdentity_of_localModels` it
  gives `divisionTwoPlaceIdentity_of_inputs`. Its page lists the steps.

### The global comparison at a local model (DKV, §B.1.a–b)

- `TwoPlaceGlobalChoices` fixes the integral subgroups and Haar measures on both sides.
  `ComparisonConstant` relates the constant of the trace comparison to the constants of the
  trace factorizations.
- `TwoPlaceBaseSummand` and `TwoPlaceBasePoint` find a summand of `L²([Aˣ])` with the
  prescribed local components: `B` at `v`, trivial at `w`, supercuspidal at an auxiliary place
  `u`. The base summand is found through the Library's division automorphic globalization, with
  local factors from `PrescribedDivisionOccurrence`, `DivisionLocalCharacterPrescription`,
  `DivisionLocalOccurrenceSupport`, `DivisionLocalChartTopology`, `FiniteOrderSupercuspidal` and
  `SupercuspidalInfiniteDimensional`.
- `TwoPlaceFibreIdentity` and `TwoPlaceGlobalIdentity` compare the sums over the summands with
  the same Hecke characters off a finite set `T₀` and the same archimedean component.
  `TwoPlaceIsolation` separates the places of `T₀` other than `v`, `w`, `u` (DKV, §B.1.b).
  `TwoPlaceFibreFiniteness` shows that the division fibre is finite and the split fibre has at
  most one element.
- `TwoPlaceOutput` and `TwoPlaceOutputHelpers` evaluate the auxiliary cuspidal test at `u`
  (from `AuxiliarySupercuspidalTest`) and conclude `HasTwoPlaceTraceIdentity`, using the
  genericity hypothesis for the split side.

### Spectral expansions and their factorization

- `CompactQuotientSummandExpansion`: the trace expansion over a Hilbert sum of irreducible
  summands of `L²` of a compact automorphic quotient.
- `SummandFactorization` and `ExactFactorizationAnyPlaces`: the factorization data of an
  irreducible summand drawn from the exact factorization hypothesis, for an arbitrary finite set
  of places.
- `SummandTraceAtHeckeTests`, `FamilyTraceAtHeckeTests`, `HeckeTestComparison` and
  `CuspidalHeckeTestTraces`: the traces of summands and of families of summands at Hecke tests,
  and the comparison of the two sides at such tests.
- `HeckeArchimedeanFibreSeparation` and `ProductCharacterIsolation`: separation by Hecke
  eigenvalues, archimedean characters and independent local characters.
- `SplitFibreSubsingleton`, `DivisionComparisonFibre`, `DivisionHeckeClassBridge`,
  `DivisionSphericalHeckeBridge`, `SummandArchimedeanClass`, `SummandArchimedeanComponent`,
  `ArchimedeanComponentTransport`, `DivisionArchimedeanChart`, `DivisionSplitLocalComparison`,
  `FactorizationCuspidalTranslate` and `GeneralLinearLocalHeckeCommutative`: the fibres of the
  comparison, the bridges to the relative finiteness hypothesis, and the charts relating the
  local and archimedean points of `Aˣ` and `GL_n`.

### Local representation theory

- `Representation.Character.CornerTrace` and `Representation.Character.RangeLinearIndependence`:
  the distribution character on a Hecke corner, and linear independence of distinct characters.
- `Representation.Hecke.CornerTransport`, `Representation.Hecke.CornerActionTransport` and
  `Representation.Hecke.IntegralCornerCommutative`: Hecke algebras under isomorphisms of groups,
  and commutativity of the integral Hecke algebra of `GL_m`.
- `Analysis.IrreducibleSubmoduleSubsets`: irreducibility of closed invariant subspaces,
  restated for subsets.

## Provenance

This is derived content, formulated for the Library. It assembles the argument of
Deligne–Kazhdan–Vignéras, §B.1.a–e and the opening of §B.1.f, from the Library statements named
in `DivisionTwoPlaceIdentityReductionStatement`. Sources: the DKV memoir in Bernstein, Deligne,
Kazhdan and Vignéras, *Représentations des groupes réductifs sur un corps local*, Hermann, 1984,
pp. 33–117 (registered as `bdkv-1984-representations-local-field`; §B.1.a–c printed pp. 78–79,
§B.1.d–e printed pp. 79–81, §B.1.f printed p. 81); A. I. Badulescu, *Correspondance de
Jacquet-Langlands pour les corps locaux de caractéristique non nulle*, Ann. Sci. École Norm.
Sup. (4) 35 (2002), 695–747 (registered as `badulescu-2002-jl-char-p`; proof of
Proposition 5.8, printed p. 734).
