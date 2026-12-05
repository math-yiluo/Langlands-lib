# Ample line bundles on complex abelian schemes have positive Riemann Weil forms

`complexAmpleWeilForm` proves `ComplexAmpleWeilFormStatement`: there is one sign
`σ ∈ {1, −1}` such that for every complex abelian scheme with a chosen
exponential and every ample line bundle `L`, some positive Riemann form on the
period lattice computes the finite Weil values of the Mumford homomorphism of `L`
with the sign `σ`. This is the complex-analytic description of polarizations in
D. Mumford, *Abelian Varieties* (Oxford University Press, 1970): the
Appell–Humbert theorem of §2, printed pp. 19–20 (the Hermitian form
`H(x, y) = E(i x, y) + i E(x, y)` of a line bundle), the Theorem of Lefschetz of
§3, printed pp. 29–30 (`H` is positive definite for ample line bundles), and §24,
Theorem 1, printed p. 237 (the Weil pairing as `exp` of the alternating form `E`).

## Proof

The theorem applies `complexAmpleWeilForm_of_appellHumbert`
(`ComplexAmpleWeilFormReduction`) to three theorems:

- `complexAppellHumbertExistence` (`ComplexAppellHumbertProof`), which proves
  `ComplexAppellHumbertExistenceStatement`: every line bundle has
  Appell–Humbert data `(F, α, c)` along the exponential;
- `complexAppellHumbertWeil` (`ComplexAppellHumbertWeil`), which proves
  `ComplexAppellHumbertWeilStatement` with the sign `−1`: the finite Weil values
  of the Mumford homomorphism are `exp(−2π i / n) ^ E(x, y)` for the integral
  form `E` of `F`;
- `ComplexAppellHumbert.complexAppellHumbertAmplePositive`
  (`ComplexAppellHumbertAmplePositiveProof`), which proves
  `ComplexAppellHumbertAmplePositiveStatement`: `E(i x, x) > 0` for `x ≠ 0`
  when `L` is ample.

The reduction takes the Riemann form `R = −E` and the sign of the conclusion to
be the negative of the Weil sign, so the sign produced here is `1`.

The proof does not use `ComplexPolarizationRiemannStatement`,
`ComplexPolarizationRiemannReductionStatement` or
`ComplexRiemannFormRealizationStatement`: the module defining the first of these
is imported only for the definitions that `ComplexAmpleWeilFormStatement` itself
is built from, and none of the imported modules proves or assumes any of the
three propositions.
