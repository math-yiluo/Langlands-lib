# Support, degree-one concentration and continuity of the local Fourier transforms

The module `Langlands.Correspondence.Laumon.LocalFourierConcentrationProof` proves
`LocalFourierConcentrationStatement` ([statement](LocalFourierComparison.md)) as the theorem
`Langlands.Henniart.Laumon.localFourierConcentration`.

The statement is Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), Proposition (2.4.2.2), printed p. 163, with the
arithmetic finite-model conclusion. Let `k` be a finite field, `ℓ ≠ char k` a prime and `ψ` a
nontrivial character of `k` with values in `Q̄_ℓ`. There is one `LocalFourierSystem` `S`,
chosen before the phase and the input, such that for every phase `φ` and every lisse `ℓ`-adic
sheaf `V` on the punctured trait, `IsLocalFourierConcentrated ℓ ψ φ S V` holds:

- the unshifted local vanishing cycles restrict to zero on `η ×_k s̄'`, the complement of the
  closed pair in the strict special fibre;
- all their cohomology sheaves outside degree `1` vanish;
- their stalk, with the action `localFourierStalkAction` of `S`, is a continuous finite-model
  representation in the sense of `IsContinuousFiniteModelStalk`
  ([module](NearbyCycleContinuity.md)).

## Proof

The theorem `localFourierConcentrationReduction`
([module](LocalFourierConcentrationReductionProof.md)) proves
`LocalFourierConcentrationReductionStatement`
([statement](LocalFourierConcentrationReductionStatement.md)): five statements together imply
`LocalFourierConcentrationStatement`. The proof applies it to the Library theorems proving these
five statements, in the order of its hypotheses.

| Statement | Statement page | Theorem | Proof module |
| --- | --- | --- | --- |
| `LocalFourierChartComparisonStatement` | [LocalFourierComparison](LocalFourierComparison.md) | `localFourierChartComparison_proof` | [LocalFourierChartComparisonProof](LocalFourierChartComparisonProof.md) |
| `FourierFiniteVanishingCyclesStatement` | [FourierFiniteCycles](FourierFiniteCycles.md) | `fourierFiniteVanishingCycles` | [FourierFiniteCyclesProof](FourierFiniteCyclesProof.md) |
| `FourierInfinityStationaryPhaseStatement` | [StationaryPhase](StationaryPhase.md) | `fourierInfinityStationaryPhase` | [StationaryPhaseProof](StationaryPhaseProof.md) |
| `AdicNearbyVanishingStalkStatement` | [NearbyCycleContinuity](NearbyCycleContinuity.md) | `adicNearbyVanishingStalk` | [AdicNearbyVanishingStalk](AdicNearbyVanishingStalk.md) |
| `LocalFourierRepresentativeStatement` | [LocalFourierConcentrationReductionStatement](LocalFourierConcentrationReductionStatement.md) | `localFourierRepresentative` | [LocalFourierRepresentativeProof](LocalFourierRepresentativeProof.md) |

In words, the inputs are: for each phase, the equivariant comparison of the shifted local
vanishing cycles with the pulled-back vanishing cycles of a global representative along the map
of charts (Laumon, Lemme (2.4.2.1), printed p. 162); the vanishing cycles of the Fourier transform at a finite target point (Proposition
(2.3.2.1) and the exact sequence of (2.3.2), printed pp. 159–160); the stationary phase at
infinity (Proposition (2.3.3.1), printed p. 161); finite generation and continuous finite
models of the nearby and vanishing stalks on charts of finite type; and the global
representatives of the local inputs ((2.2.2), printed pp. 156–157).

The proof is the single application

```lean
localFourierConcentrationReduction localFourierChartComparison_proof
  fourierFiniteVanishingCycles fourierInfinityStationaryPhase adicNearbyVanishingStalk
  localFourierRepresentative
```

All declarations are in the namespace `Langlands.Henniart.Laumon`, all statements are taken in the
same universe `u`, and the module imports the reduction and the five proof modules.
`#print axioms localFourierConcentration` lists only `propext`, `Classical.choice` and
`Quot.sound`.
