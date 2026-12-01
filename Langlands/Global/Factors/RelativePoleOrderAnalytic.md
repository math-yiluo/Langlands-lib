# Orders at `s = 0` of rational functions of `q^(-s)`

Module `Langlands.Global.Factors.RelativePoleOrderAnalytic`.
Analytic lemmas used for the certified pole comparisons of
`Langlands.Global.PoleComparison.RelativeCertifiedPoleComparisons`. The module states
nothing about representations.

## Provenance

Derived. These are elementary facts about meromorphic functions. The relevant
convention is `relativeSpectralFunction F v R s = R(q^(-s))`, from the published
`RelativePolePairingStatement`. With it, a pole of order `m` of an L-factor at
`s = 0` is a meromorphic order `-m` (`RealizesPairingAtZero`).

## Content (namespace `Langlands.Global.PoleComparison`)

- `meromorphicOrderAt_polynomial_eval`: a nonzero polynomial `p` has meromorphic
  order `rootMultiplicity a p` at `a`. Write `p = (X - a)^m q` with `q(a) ≠ 0`
  (`Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd`).
- `eventually_polynomial_eval_ne_zero`: a nonzero polynomial has no zeros in a
  punctured neighbourhood of any point.
- `meromorphicAt_ratFunc_eval`: `x ↦ R(x)` is meromorphic everywhere, because it is
  `num(x) / denom(x)` by definition of `RatFunc.eval`.
- `ratFunc_eval_inv_algebraMap_eventuallyEq`, `meromorphicOrderAt_ratFunc_eval_inv`:
  near any `a`, `(1/P)(x) = 1/P(x)`, so the order of `1/P` at `a` is
  `-rootMultiplicity a P`. The proof uses `RatFunc.eval_mul` away from the zeros of
  the denominator.
- `differentiable_spectralPoint`, `deriv_spectralPoint_zero_ne_zero`:
  `φ(s) = q^(-s)` is entire, `φ(0) = 1`, and `φ'(0) = -log q ≠ 0` for `q > 1`.
- `meromorphicAt_spectral`, `meromorphicOrderAt_spectral_zero`: `s ↦ R(q^(-s))` is
  meromorphic everywhere. Its order at `0` is the order of `R` at `X = 1`, by
  Mathlib's `meromorphicOrderAt_comp_of_deriv_ne_zero`.
- `meromorphicOrderAt_spectral_inv_zero`: the order of `1/P(q^(-s))` at `0` is
  `-rootMultiplicity 1 P`.
- `exists_holomorphicUnitAt_mul_eventuallyEq`: two meromorphic germs with the same
  finite order differ by a holomorphic nonzero factor `b` on a punctured
  neighbourhood. Write both as `(z - z₀)^n` times analytic nonzero functions `F`, `G`
  and take `b = G/F`.
- `exists_regularPairComparisonsAt`: if two families of meromorphic germs have equal
  finite orders at `z`, then `RegularPairComparisonsAt` holds for the comparison
  datum with no omitted places, right boundary `1` and the left boundary from the
  previous lemma.
- `orderAtOne`, `orderAtOneInt`, `orderAtOneHom`: the order at `X = 1` of a rational
  function. `orderAtOneInt R` is `rootMultiplicity 1 num - rootMultiplicity 1 denom`.
  `orderAtOne_eq` identifies it with the meromorphic order for `R ≠ 0`.
  `orderAtOneInt_mul` gives multiplicativity, and `orderAtOneHom` is the resulting
  additive homomorphism on `Additive (RatFunc ℂ)ˣ`. `orderAtOneInt_inv_algebraMap`
  computes `orderAtOneInt (1/P) = -rootMultiplicity 1 P`.
- `meromorphicOrderAt_spectral_zero_eq`: the order at `0` of `R(q^(-s))` is
  `orderAtOneInt R` for `R ≠ 0`.
- `pairing_generator_generator`: the coefficient pairing of two basis classes is the
  Kronecker delta.
