# Positive Riemann forms are Weil forms of ample line bundles

`complexRiemannFormRealization_of_appellHumbert` proves that
`ComplexRiemannFormRealizationStatement` follows from two propositions:

- `ComplexAppellHumbertWeilStatement` (module `ComplexAppellHumbertStatement`):
  there is a sign `σ ∈ {1, −1}` such that for every ample line bundle `M` and
  every Appell–Humbert datum `(F, α, c)` of `M`,
  `IsComplexWeilForm P u W σ (lineBundleMumford P A W M) F.integralForm`;
- `ComplexAppellHumbertPositiveMultipleStatement`: an integral alternating form
  `E` with `E(i x, x) > 0` for `x ≠ 0` has a positive multiple `N E` that is the
  integral form of an Appell–Humbert datum of some ample line bundle `M`.

The sign of the conclusion is `−σ`. The proof does not use
`ComplexPolarizationRiemannStatement`,
`ComplexPolarizationRiemannReductionStatement`,
`ComplexRiemannFormRealizationStatement`, or the existence and positivity
statements of `ComplexAppellHumbertStatement`. From the module
`ComplexAmpleWeilFormReduction` it uses only the sign-change lemma
`isComplexWeilForm_neg`.

Throughout, `A` is an abelian scheme over `Spec ℂ`, `u` is its actual
exponential with period lattice `Λ`, `W` is a dual presentation, and for a
homomorphism `λ : A → A^∨` the Weil value of periods `x, y` at level `n > 0` is the
finite Weil pairing of `exp(x / n)` with `λ(exp(y / n))`
(`complexPolarizationWeilValue`).

## The mathematical argument

Let `R` be a positive Riemann form and `E = −R`. Then `E(i x, x) = R(x, i x) > 0`
for `x ≠ 0`. The second proposition gives `N > 0`, an ample `M` and an
Appell–Humbert datum of `M` with integral form `N E`. The Weil statement then says
that the Weil value of `φ_M` at level `n` is `exp(2πiσ / n) ^ (N E(x, y))`.

1. *`φ_M` kills `A[N]`.* At level `N` these values are
   `exp(2πiσ / N) ^ (N E(x, y)) = 1`. Every `N`-torsion point is
   `exp(x / N)` for a period `x`. So `φ_M(t)` pairs trivially with all of
   `A[N]` for every `t ∈ A[N]`, and the nondegeneracy of the Weil pairing over
   `ℂ`, where `N` is invertible, gives `φ_M(t) = 0`.
2. *Division.* Since `A[N]` is finite étale, a homomorphism that vanishes on
   `A[N]` is `N` times a homomorphism. So `φ_M = N μ` for some
   `μ : A → A^∨`.
3. *Weil values of `μ`.* The finite Weil pairings are compatible with the
   transitions between levels: the pairing at level `n` of the images of two
   `n N`-torsion points under multiplication by `N` is the `N`-th power of their
   pairing at level `n N`. Multiplication by `N` sends `exp(x / (n N))` to
   `exp(x / n)` and commutes with `μ`. So the Weil value of `μ` at level `n` is
   the `N`-th power of the Weil value of `μ` at level `n N`. That `N`-th power
   is the level `n N` pairing of `exp(x / (n N))` with
   `N μ(exp(y / (n N))) = φ_M(exp(y / (n N)))`, which is the Weil value of
   `φ_M` at level `n N`. Hence the Weil value of `μ` at level `n` is
   `exp(2πiσ / (n N)) ^ (N E(x, y)) = exp(2πiσ / n) ^ E(x, y)`.
4. *Sign change.* Replacing `σ` by `−σ` and `E` by `−E = R` does not change
   `exp(2πiσ / n) ^ E(x, y)`. So the Weil values of `μ` are
   `exp(2πi(−σ) / n) ^ R(x, y)`.
5. *`μ` is polarized.* `N μ = φ_M` has an ample Mumford presentation. By the
   division theorem for polarizations over an algebraically closed field,
   `μ` is then the Mumford map of an ample line bundle `L`, and `φ_L = μ`.

So `L` is ample and its Mumford map has Weil form `R` with the sign `−σ`, which is
`1` or `−1`.

## The Lean proof

- `ComplexRiemannForm.negAlternatingForm` is `−R` as a
  `ComplexIntegralAlternatingForm`. Its integral form is `−R.integralForm`
  (`negAlternatingForm_integralForm`). `negAlternatingForm_positive` proves
  `(−R)(i x, x) > 0` for `x ≠ 0` from the positivity of `R` and
  `LinearMap.BilinForm.IsAlt.neg_eq`.
- `complexRootValue` is the complex number underlying a root of unity in the
  global sections of `Spec ℂ`, through `Scheme.ΓSpecIso`. The lemmas
  `complexRootValue_injective`, `complexRootValue_zero` (the neutral element
  goes to `1`), `complexRootValue_nsmul` (`k • ζ` goes to the `k`-th power) and
  `complexRootValue_transition` (the transition from level `m` to a divisor `n`
  goes to the `(m / n)`-th power) record its behaviour.
  `complexPolarizationWeilValue_eq_complexRootValue` states that
  `complexPolarizationWeilValue` is, by definition, the `complexRootValue` of
  `finiteWeilLevelBilinearMap` at `u.periodTorsionMap n hn x` and the image of
  `u.periodTorsionMap n hn y` under `GroupScheme.Tate.levelMap`.
- `complexBase_isUnit_natCast` shows that positive natural numbers are units in
  the global sections of `Spec ℂ`. `complex_exp_two_pi_I_div_mul_pow` is the
  identity `exp(2πiε / (n N)) ^ N = exp(2πiε / n)`.
- `levelMap_eq_zero_of_isComplexWeilForm_nsmul` is step 1. It uses
  `ComplexExponential.periodTorsionMap_surjective` for both arguments,
  `Complex.exp_int_mul_two_pi_mul_I`, and the nondegeneracy theorem
  `geometricFiniteWeilNondegeneracy` with the transition hypothesis supplied by
  `relativeFiniteWeilTransition`.
- `exists_nsmul_eq_of_isComplexWeilForm_nsmul` is step 2. It applies
  `Tate.exists_nsmul_eq_iff_levelMap_eq_zero` with `torsionFiniteEtale` and
  `complexBase_isUnit_natCast`.
- `isComplexWeilForm_of_nsmul` is step 3. It rewrites the level-`n` torsion
  points by `ComplexExponential.transition_periodTorsionMap`, commutes the
  transition with `levelMap` (`GroupScheme.Tate.levelMap_transition`), applies
  `finiteWeilLevelBilinearMap_transition` (with `relativeFiniteWeilTransition`)
  and `complexRootValue_transition`, and moves the `N`-th power into the second
  argument by `map_nsmul` and `Tate.levelMap_nsmul`. The hypothesis at level
  `n N` and `complex_exp_two_pi_I_div_mul_pow` finish the computation.
- `exists_isAmple_lineBundleMumford_eq_of_nsmul` is step 5. The presentation of
  `N μ = φ_M` comes from `hasAmpleMumfordPresentation_lineBundleMumford`.
  `algebraicallyClosedFieldPolarizationDivision` produces an ample `L` whose
  parameter map is that of `μ`. `lineBundleMumford_parameterMap_eq` and
  `DualWitness.parameterMap_injective` then give `lineBundleMumford P A W L = μ`.
- `complexRiemannFormRealization_of_appellHumbert` assembles these steps. It
  takes `σ` from the Weil statement, applies the second proposition to
  `R.negAlternatingForm`, and uses `isComplexWeilForm_neg` for step 4. It then
  returns the disjunct for `−σ`: the second disjunct when `σ = 1`, the first
  when `σ = −1`.
