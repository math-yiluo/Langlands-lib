# Vanishing cycles of the Fourier transform at a finite target point

The module `Langlands.Correspondence.Laumon.FourierFiniteCyclesProof` proves
`FourierFiniteVanishingCyclesStatement` ([statement](FourierFiniteCycles.md)) as the theorem
`Langlands.Henniart.Laumon.fourierFiniteVanishingCycles`.

The statement is Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), Proposition (2.3.2.1) and the exact sequence of
(2.3.2), pp. 159–160, with the exchange of vanishing-cycles triangles of SGA 7 XIII (2.1.7.1).
Let `k` be a finite field, `ℓ ≠ char k` a prime, `ψ` a character of `k` (possibly trivial), `κ`
a finite field over `k` and `a ∈ κ`. For every bounded constructible complex `K` on the affine
line `A` with perverse Weil realization, the stalk of the vanishing cycles of the shifted
extended kernel `B = B_K[1]` at `(∞, s̄)` and the vanishing cycles of the transform `K'` at the
geometric special point of the trait at `a` have cohomology only in degree `−1`. Moreover there
are compatible systems of maps `S`, `T` on the chosen vanishing cycles of the two charts and a
family of third components `t_K` such that, for every `K`, the conditions of
`IsFiniteFourierStalkComparison` hold: the vanishing cycles of `B` are zero on `A × s̄`, `t_K`
completes the base change and the proper exchange of nearby cycles to an exchange of
vanishing-cycles triangles along the strict finite chart, and the restriction
`RΦ_{η̄}(K') ⟶ RΦ(B)_{(∞, s̄)}` built from `t_K` is an isomorphism, equivariant for the
arithmetic Galois group of the trait and natural in `K`.

## Proof

The theorem `fourierFiniteVanishingCyclesReduction` ([module](FourierFiniteCyclesReduction.md))
proves `FourierFiniteVanishingCyclesReductionStatement`
([statement](FourierFiniteCyclesReductionStatement.md)): five statements together imply
`FourierFiniteVanishingCyclesStatement`. The proof applies it to the Library theorems proving
these five statements, in the order of its hypotheses.

| Statement | Statement page | Theorem | Proof module |
| --- | --- | --- | --- |
| `ArithmeticFourierTraitRestrictionStatement` | [FourierTraitRestriction](FourierTraitRestriction.md) | `arithmeticFourierTraitRestriction` | [FourierTraitRestrictionProof](FourierTraitRestrictionProof.md) |
| `VanishingCyclesNaturalProperExchangeStatement` | [VanishingCyclesNaturalProperExchange](VanishingCyclesNaturalProperExchange.md) | `vanishingCyclesNaturalProperExchange` | [VanishingCyclesNaturalProperExchangeProof](VanishingCyclesNaturalProperExchangeProof.md) |
| `FiniteFourierChartAcyclicityStatement` | [KernelAcyclicity](KernelAcyclicity.md) | `finiteFourierChartAcyclicity` | [FiniteFourierChartAcyclicityProof](FiniteFourierChartAcyclicityProof.md) |
| `PerverseFiniteTraitVanishingDegreeStatement` | [FourierFiniteCyclesReductionStatement](FourierFiniteCyclesReductionStatement.md) | `perverseFiniteTraitVanishingDegree` | [PerverseFiniteTraitVanishingDegree](PerverseFiniteTraitVanishingDegree.md) |
| `TrivialCharacterFiniteChartAcyclicityStatement` | [FourierFiniteCyclesReductionStatement](FourierFiniteCyclesReductionStatement.md) | `trivialCharacterFiniteChartAcyclicity` | [TrivialCharacterFiniteChartAcyclicityProof](TrivialCharacterFiniteChartAcyclicityProof.md) |

In words, the inputs are: invertibility of the restriction of the arithmetic Fourier transform
to the trait; a natural, Galois-equivariant proper exchange of vanishing cycles along strict
chart maps (SGA 7 XIII (2.1.7.1)); vanishing of the vanishing cycles of the kernel on the open
`A × s̄` of the finite chart, for every character; concentration in degree `−1` of the
vanishing cycles at the finite trait of a complex with perverse Weil realization (Laumon,
(2.3.2)); and, for the trivial character, vanishing of the vanishing cycles of the shifted
extended kernel on the whole special fibre of the finite chart.

The proof is the single application

```lean
fourierFiniteVanishingCyclesReduction arithmeticFourierTraitRestriction
  vanishingCyclesNaturalProperExchange finiteFourierChartAcyclicity
  perverseFiniteTraitVanishingDegree trivialCharacterFiniteChartAcyclicity
```

All declarations are in the namespace `Langlands.Henniart.Laumon`, and the module imports the
reduction and the five proof modules. `#print axioms fourierFiniteVanishingCycles` lists only
`propext`, `Classical.choice` and `Quot.sound`.
