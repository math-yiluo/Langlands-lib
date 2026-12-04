# `κ`-lifts of discrete series from the global trace comparison

The module `Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftReduction` proves that
Henniart–Herb, Theorem 8.1 (A)(i), follows from the global trace comparison of §§8.2–8.11 and
Lemma 8.13, the local nonvanishing of §8.12 and the regular transfer of Theorem 3.8.

## Statement

`CyclicInductionDiscreteSeriesLiftFromGlobalComparisonStatement.{u, v, uV, uW}` is the
implication

```
CyclicInductionDiscreteSeriesGlobalComparisonStatement.{u, v, uV, uW} →
  CyclicInductionDiscreteSeriesTraceNonvanishingStatement.{u, v, uW} →
  CyclicInductionRegularTransferStatement.{u, v} →
  CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW}
```

The universes are those of the base field `F` (`u`), the extension field `E` (`v`), the space
of the lift (`uV`) and the space of the discrete series (`uW`). The theorem
`cyclicInductionDiscreteSeriesLiftFromGlobalComparison` proves the implication at all four
universe parameters, using only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The four propositions are in the Library:

- `CyclicInductionDiscreteSeriesGlobalComparisonStatement` (module
  `Langlands.BaseChange.CyclicInductionDiscreteSeriesGlobalComparisonStatement`): at a
  realization of `E/F` as the completion at a finite place `v₀` of a cyclic extension of number
  fields, split at the infinite places and with inert places of arbitrarily large norm, every
  irreducible square-integrable `τ` of `GL_m(E)` has an irreducible admissible unitarizable
  generic `π` of `GL_{md}(F)`, a `κ`-intertwiner `A` and a constant `c` with
  `tr τ(f) = c · tr(π(φ) ∘ A)` for all Haar measures and all regularly supported matching
  pairs `(φ, f)`;
- `CyclicInductionDiscreteSeriesTraceNonvanishingStatement` (module
  `Langlands.BaseChange.CyclicInductionDiscreteSeriesTraceNonvanishingStatement`): for every
  Haar measure `μH` there is a Schwartz–Bruhat function `f` on `GL_m(E)` supported in the
  elements regular semisimple in `GL_{md}(F)`, with `IsKappaTransferCompatible b κ σ₀ e₀ μH f`
  and `tr τ(f) ≠ 0`;
- `CyclicInductionRegularTransferStatement` (module
  `Langlands.BaseChange.CyclicInductionRegularTransferStatement`): Theorem 3.8 (i) and (ii);
- `CyclicInductionDiscreteSeriesLiftStatement` (module
  `Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement`): Theorem 8.1 (A)(i).

## Proof

Fix the local data `F`, `E`, `σ₀`, `d`, `m`, `κ`, `b`, `e₀` and the discrete series `τ`.

1. `TraceFormula.cyclicFieldGlobalization` (module
   `Langlands.TraceFormula.CyclicFieldGlobalizationProof`), applied to `E` with
   `Field.toIsField E`, gives number fields `K` and `L`, a generator `σK`, the splitting at the
   infinite places, the place `v₀` with the isomorphisms `φ` and `ψ`, and the supply of inert
   places. The supply of split places is not used.
2. The global comparison applied to these data gives `V`, `π`, `hπ`, `A`, `c`, the
   irreducibility, unitarizability and genericity of `π`, `IsKappaIntertwiner κ π A`, and the
   identity `Character.distribution μH τ _ f = c * twistedDistribution μG π hπ A φ'` for all
   Haar measures and regularly supported matching pairs.
3. `c ≠ 0`. Equip `GL_{md}(F)` and `GL_m(E)` with their Borel σ-algebras and take the Haar
   measures `μG = Measure.haar` and `μH = Measure.haar`. The nonvanishing statement gives `f`,
   supported in the elements regular semisimple in `GL_{md}(F)`, transfer-compatible and with
   `tr τ(f) ≠ 0`. Part (ii) of the regular transfer gives a regularly supported `φ'` with
   `AreKappaMatching b κ σ₀ e₀ μG μH φ' f`. If `c = 0`, the identity of step 2 gives
   `tr τ(f) = 0`, a contradiction.
4. The lift is `π` with the same `V`, `hπ`, `A` and constant `c⁻¹`. The conditions of
   `IsKappaLift` are `c⁻¹ ≠ 0`, `IsKappaIntertwiner κ π A` and, for every Haar pair and
   regularly supported matching pair, `twistedDistribution μG π hπ A φ' = c⁻¹ * tr τ(f)`,
   which is the identity of step 2 multiplied by `c⁻¹`.

## Sources

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, source ID `henniart-herb-1995-induction`.
Theorem 8.1 (printed p. 173) and its proof, §§8.2–8.13 (printed pp. 173–179): the end of §8.11
gives `tr τ(f) = c · tr(π(φ) ∘ A)` and §8.12 shows `c ≠ 0` with the test function of the
nonvanishing statement and Theorem 3.8 (ii) (printed p. 142).
[DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
