# Sign-weighted sums and the compact picture of the real principal series

Polynomials in the matrix entries `X_{ij}` of `O(n)` produce vectors of a real principal series. The construction is `RealGramFunction.gramFunction`, and a polynomial qualifies when it has the sign parity `HasSignParity χ P` of the characters `χ`. Both are defined in `Langlands.Representation.Archimedean.RealGramFunction`. This module, in the namespace `RealCompactPicture`, supplies three tools for the nonvanishing argument of `RealSingletonNonvanishing`:

- a weighted sum of sign translates giving polynomials of prescribed sign parity;
- row monomials with no common zero on `O(n)`;
- the upper triangular factor in the decomposition `g = b κ̂(g)`.

## Signs indexed by Booleans

`boolSign b` is `-1` for `true` and `1` for `false`. The module proves:

- multiplicativity under `xor` (`boolSign_xor`);
- `boolSign b * boolSign b = 1` (`boolSign_mul_self`);
- `signReal (boolSign b) = boolSign b` (`signReal_boolSign`);
- injectivity (`boolSign_injective`).

## Sign-weighted sums

- `signSubst ε P` substitutes `ε_i X_{ij}` for `X_{ij}`. `eval_signSubst` computes its evaluation.
- `signCharacter p b = ∏_l boolSign(b_l)^{p_l}`, viewed in `ℂ`. It squares to one (`signCharacter_mul_self`).
- `signProjection p P = ∑_b signCharacter p b · signSubst (boolSign ∘ b) P`, a sum over all `b : Fin n → Bool`. Division by \(2^n\) gives the projection onto polynomials of the prescribed parity. `eval_signProjection` evaluates the sum without this division.
- `hasSignParity_signProjection`: let `χ : ℕ → ℝˣ → ℂ` and `p : Fin n → ℕ` satisfy `χ_l(sgn x) = sgn(x)^{p_l}` for all `l : Fin n` and `x ∈ ℝˣ`. Then `signProjection p P` has the sign parity of `χ` for every `P`. The proof reindexes the sum over `b` by `b ↦ b xor t`, where `t` records the signs of the row scalars.
- On `O(n)`, `orthogonalEval_signProjection` evaluates the weighted sum as `∑_b signCharacter p b · P(diag(boolSign ∘ b) k)`, where `diag(boolSign ∘ b) = signDiagonal (boolSign ∘ b)` and `orthogonalEval` is the evaluation of a polynomial on `O(n)`.

## Row monomials

- `rowPolynomial p c = ∏_l X_{l, c(l)}^{p_l}` takes one entry from each row, for `c : Fin n → Fin n`.
- `hasSignParity_rowPolynomial`: under the same hypothesis on `χ` and `p`, each row monomial has the sign parity of `χ`.
- `one_le_sum_norm_orthogonalEval_rowPolynomial`: if `p_l ≤ 1` for every `l`, then `1 ≤ ∑_c |∏_l k_{l, c(l)}^{p_l}|` for every `k ∈ O(n)`. The sum factors as `∏_l ∑_j |k_{lj}|^{p_l}`. A factor with `p_l = 0` equals `n ≥ 1`. A factor with `p_l = 1` is at least `∑_j k_{lj}² = 1`, because `|k_{lj}| ≤ 1`.

## The upper triangular part

`isUpperTriangular_mul_inv_signedOrthogonalPart g`: for `g ∈ GL_n(ℝ)`, the matrix `g κ̂(g)⁻¹` is upper triangular. Here `κ̂ = PrincipalSeriesExtension.signedOrthogonalPart` is the signed orthogonal part.

Proof. Take the real Iwasawa decomposition `g = a u k` (`Langlands.Archimedean.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact`). `PrincipalSeriesExtension.signedOrthogonal_mul` gives `κ̂(g) = diag(sgn a) k`. Hence `g κ̂(g)⁻¹ = a u diag(sgn a)`, which is upper triangular.
