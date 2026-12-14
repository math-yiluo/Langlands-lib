# Proof of `CyclicInductionDiscreteSeriesLiftStatement`

The module `Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftProof` proves

`theorem cyclicInductionDiscreteSeriesLift :
  CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW}`

with the universes `u` of `F`, `v` of `E`, `uV` of the space of `π` and `uW` of the space of
`τ` independent. This is Theorem 8.1(A)(i) of Henniart–Herb, *Automorphic induction for GL(n)
(over local non-archimedean fields)*, Duke Math. J. 78 (1995), in characteristic zero.
Let `E/F` be a cyclic extension of nonarchimedean local fields of degree `d` with
generator `σ₀`. For `m > 0`, fix the transfer data `κ`, `b` and `e₀` of
`CyclicInductionDiscreteSeriesLiftStatement`. Every irreducible representation `τ` of
`GL_m(E)` square-integrable modulo the centre has an irreducible admissible unitarizable
generic lift `π` to `GL_{md}(F)`. A nonzero intertwiner `A` from `(κ ∘ det) ⊗ π` to `π`
and a nonzero scalar `c` satisfy `tr(π(φ) ∘ A) = c · tr τ(f)` for every pair of Haar
measures and every regular matching test pair `(φ, f)` as in `IsKappaLift`.

## Proof

`cyclicInductionDiscreteSeriesLiftFromGlobalComparison` uses
`TraceFormula.cyclicFieldGlobalization` to realize the given extension at a place of a
cyclic extension of number fields. This includes the ramified case.

At that place `cyclicInductionDiscreteSeriesSpectralComparison` in
`Langlands.BaseChange.CyclicInductionDiscreteSeriesSpectralComparisonProof` gives an
identity for the sum of the traces of the `d` conjugates of `τ`, allowing the sum to
vanish identically. The underlying comparison uses the ordinary simple trace formula
over the extension and the determinant-weighted simple trace formula over the base.
Auxiliary matching and the spherical fundamental lemma let the distinguished matching
pair vary with fixed coefficients away from that place. In passing from the Hecke
fibre to the Galois sum, each orbit member occurs with multiplicity equal to the order
of its stabilizer. The spectral reduction transports the surviving base representation
and intertwiner to the prescribed universe `uV` when the base fibre is nonempty.

`cyclicInductionDiscreteSeriesGlobalComparisonFromSpectral` applies
`cyclicInductionGaloisTraceInvariance` to replace the sum on matching tests by
`d · tr τ(f)`. By `cyclicInductionDiscreteSeriesTraceNonvanishing` there is a compatible
regular test `f` with nonzero trace. `cyclicInductionRegularTransfer` gives a matching
regular test `φ`, so the sum cannot vanish identically. Dividing by `d` and rescaling
the tests to account for Haar measure changes gives
`tr τ(f) = a · tr(π(φ) ∘ A)` for all Haar choices and regular matching pairs.

Finally the lift reduction uses the same nonvanishing and transfer results to see that
`a ≠ 0`. Keeping the intertwiner and taking `c = a⁻¹` gives the required identity.

## Sources

- G. Henniart, R. Herb, *Automorphic induction for GL(n) (over local non-archimedean fields)*,
  Duke Math. J. 78 (1995), 131–192, Theorem 8.1(A)(i), §4.4 and §§8.2–8.13
  (`henniart-herb-1995-induction`).
