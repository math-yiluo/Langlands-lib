# Logarithmic Siegel bounds for derivatives of weighted square-integrable adelic forms

The theorem `Langlands.Global.logSquareIntegrableSiegelDerivativeBounds` in module
`Langlands.Global.AdelicLogSquareIntegrableSiegelDerivativeBoundsProof` has type
`LogSquareIntegrableSiegelDerivativeBoundsStatement`. For a Siegel point `x` with torus
coordinate `a`, the bound for each archimedean derivative word `D` is
`‖D Φ(x)‖ ≤ C_D · √δ₀(a) · σ(x)^m`, where `δ₀` is `siegelModulus` and `σ` is
`adelicLogHeight`. The exponent `m` comes from the weighted square-integrability of `Φ` and
works for every word, including the empty word. [Statement](AdelicLogSquareIntegrableSiegelDerivativeBounds.md)

## Proof

The Lean theorem applies `logSquareIntegrableSiegelDerivativeBounds_of_reduction` to
`adelicLocalL2DerivativeBound` and `siegelRationalConjugateCounting`, in that order.
[Reduction](AdelicLogSquareIntegrableSiegelDerivativeReduction.md)

1. For a fixed `D`, `adelicLocalL2DerivativeBound` bounds `‖D Φ(x)‖²` by a constant times the
   Haar integral of `‖Φ(x s)‖²` over a compact set `S`. The local estimate uses an elliptic
   equation on the archimedean slices and the open subgroup fixing `Φ` at the finite places.
   [Local derivative bound](AdelicLocalL2DerivativeBoundProof.md)
2. Set `f = Φ / σ_{[G]}^m` on the rational quotient. On `x S` one has
   `σ_{[G]}([x s]) ≤ σ(x s) ≤ L σ(x)` for a constant `L` depending on `S`. Transporting the
   integral to the quotient bounds it by `(L σ(x))^{2m}` times the squared `L²` norm of `f`
   times the multiplicity bound `#(G(F) ∩ x (S S⁻¹) x⁻¹)`.
3. `siegelRationalConjugateCounting` applied to `S S⁻¹` bounds this count by `B δ₀(a)` uniformly
   over the given Siegel points. Taking square roots yields the factor `√δ₀(a)` and leaves the
   height exponent equal to `m`. The constants from the local estimate, the height comparison,
   the quotient norm and the count enter `C_D`.
   [Siegel rational point count](AdelicSiegelRationalConjugateCountingProof.md)

## Source

The statement adapts the implication (ii) ⇒ (i) of Delorme, *On the spectral theorem of
Langlands*, Adv. Math. 426 (2023), 109107, Proposition 3.5 (p. 12), with the Siegel bounds of
Lemma 3.2 (p. 11) and the half-modulus comparison of Lemma 2.1(i) (p. 8). The reduction uses the
local elliptic estimate in step 1 to work with the weighted `L²` norm of `Φ` itself. The
published PDF is registered as `delorme-2023-spectral-theorem-langlands` with file SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
