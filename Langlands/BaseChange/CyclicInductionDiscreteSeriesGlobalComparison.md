# Proof of `CyclicInductionDiscreteSeriesGlobalComparisonStatement`

The module `Langlands.BaseChange.CyclicInductionDiscreteSeriesGlobalComparison` proves

`theorem cyclicInductionDiscreteSeriesGlobalComparison :
  CyclicInductionDiscreteSeriesGlobalComparisonStatement.{u, v, uV, uW}`

at all four universe parameters. These are `u` of the base field `F`, `v` of the extension `E`, `uV` of
the space of the representation `π` of `GL_{md}(F)` and `uW` of the space of the discrete series
`τ` of `GL_m(E)`.

This is the trace identity of Henniart–Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), §§8.2–8.11 with Lemma 8.13 (printed
pp. 173–179). Let `E/F` be a cyclic extension of degree `d` of nonarchimedean local fields of
characteristic zero with generator `σ₀`, realized at a finite place `v₀` of a cyclic extension
`L/K` of number fields that is split at the infinite places and has inert places of arbitrarily
large norm, with transfer data `κ`, `b`, `e₀`. Then for every irreducible square-integrable
representation `τ` of `GL_m(E)` there are an irreducible, unitarizable, generic admissible
representation `π` of `GL_{md}(F)`, a `κ`-intertwiner `A` and a constant `c` such that
`tr τ(f) = c · tr(π(φ) ∘ A)` for every pair of Haar measures `μG` on `GL_{md}(F)` and `μH`
on `GL_m(E)` and every `κ`-matching pair `(φ, f)` of Schwartz–Bruhat functions for these measures.
Here `φ` has regular support, and every element where `f` is nonzero must be regular semisimple
in `GL_{md}(F)` under the restriction embedding. The page of
`Langlands.BaseChange.CyclicInductionDiscreteSeriesGlobalComparisonStatement` states the
proposition in detail.

## Proof

The theorem `cyclicInductionDiscreteSeriesGlobalComparisonFromSpectral` (module
`Langlands.BaseChange.CyclicInductionDiscreteSeriesGlobalComparisonReduction`) proves that the
target follows from three propositions. We supply the following proofs.

- `cyclicInductionDiscreteSeriesSpectralComparison` in
  `Langlands.BaseChange.CyclicInductionDiscreteSeriesSpectralComparisonProof` gives a dichotomy
  for one pair of Haar measures (§§8.2–8.11). Either the Galois sum
  `∑_{j < d} tr (τ ∘ GL_m(σ₀^j))(f)` equals `c · tr(π(φ) ∘ A)` on all such matching pairs,
  or it vanishes on all of them. The comparison uses the ordinary and weighted simple trace
  formulas, regular transfer, tests at two inert auxiliary places and spherical matching.
- `cyclicInductionGaloisTraceInvariance` in
  `Langlands.BaseChange.CyclicInductionGaloisTraceInvariance` identifies each summand with
  `tr τ(f)` on the regularly supported matching pairs (§4.4, Remark 2).
- `cyclicInductionDiscreteSeriesTraceNonvanishing` in
  `Langlands.BaseChange.CyclicInductionDiscreteSeriesTraceNonvanishing` gives a regularly
  supported transfer-compatible test with `tr τ(f) ≠ 0` (§8.12).

Thus the sum is `d · tr τ(f)`. Regular transfer (Theorem 3.8 (ii)) supplies a matching
partner for the test with nonzero trace, ruling out the vanishing alternative since `d > 0`.
In the other case, write the given measures as `s μG₀` and `t μH₀` for the fixed measures
of the comparison. Then `(s φ, t f)` matches for the fixed measures. Linearity of both
distributions gives the identity for the given measures with scalar `c / d`, independent
of `s` and `t`.
