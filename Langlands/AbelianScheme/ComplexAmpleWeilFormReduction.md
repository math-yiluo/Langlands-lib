# Positive Riemann Weil forms of ample line bundles from Appell–Humbert data

`complexAmpleWeilForm_of_appellHumbert` proves that
`ComplexAmpleWeilFormStatement` follows from the three propositions of
`ComplexAppellHumbertStatement`:

- `ComplexAppellHumbertExistenceStatement` (every line bundle has Appell–Humbert
  data `(F, α, c)` along the actual exponential),
- `ComplexAppellHumbertWeilStatement` (a uniform sign `σ` with
  `IsComplexWeilForm P u W σ (lineBundleMumford P A W L) F.integralForm` for
  ample `L` and any Appell–Humbert data `(F, α, c)` of `L`),
- `ComplexAppellHumbertAmplePositiveStatement` (`E(i x, x) > 0` for `x ≠ 0` when
  `L` is ample, where `E = F.realForm`).

The sign of the conclusion is `−σ`, and the Riemann form is `R = −E`. This is the
sign change described in `ComplexAmpleWeilFormStatement.md`: Mumford's Hermitian
form is positive when `E(i x, x) > 0`, while `ComplexRiemannForm` asks for
`R(x, i x) > 0`.

## Proof

- `ComplexIntegralAlternatingForm.negRiemannForm` turns an integral alternating
  form `F` with `F.realForm (i x) x > 0` for all `x ≠ 0` into a
  `ComplexRiemannForm` whose real and integral forms are the negatives of those
  of `F`. Agreement on the lattice, the alternating property and invariance under
  `i` pass to the negatives. Positivity holds because an alternating form
  satisfies `−E(x, i x) = E(i x, x)` (`LinearMap.BilinForm.IsAlt.neg_eq`).
  `negRiemannForm_integralForm` records that its integral form is
  `−F.integralForm`.
- `isComplexWeilForm_neg` shows that `IsComplexWeilForm P u W ε lam E` implies
  `IsComplexWeilForm P u W (−ε) lam (−E)`. With
  `ζ = exp(2πi ε / n)` one has `exp(2πi (−ε) / n) = ζ⁻¹` (`Complex.exp_neg`),
  and `(ζ⁻¹) ^ (−k) = ζ ^ k` for integers `k`.
- The main theorem takes the sign `σ` of the Weil statement and uses `−σ`,
  which is again `1` or `−1`. For given `P`, `A`, `u`, `W` and an ample `L`, the
  existence statement supplies `(F, α, c)`. The positivity statement makes
  `F.negRiemannForm` available, and the Weil statement for `(F, α, c)`, together
  with `isComplexWeilForm_neg`, gives the required identity for its integral form
  `−F.integralForm`.

The proof does not use `ComplexPolarizationRiemannStatement`,
`ComplexPolarizationRiemannReductionStatement` or
`ComplexRiemannFormRealizationStatement`.
