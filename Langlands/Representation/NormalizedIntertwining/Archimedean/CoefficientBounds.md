# A majorant of the coefficient function at the forward points

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.CoefficientBounds`.
Notation as in `CoefficientFunction`.

## The majorant

- `leviMajorant κ s z = ‖χ_s(m(z))‖`, continuous (`continuous_leviMajorant`).
- `leviMajorant_of_eq_mul`: if `z = p k` with `p ∈ P_B` and `k ∈ K`, its value is
  `‖χ_s(leviProjection p)‖`: the Iwasawa decompositions differ by a compact Levi element
  (`CompactFactor.exists_leviCompact_of_eq_mul`), on which `χ_s` has absolute value one.
- `leviMajorant_mul_unitary`: it is invariant under right translation by `K`.
- `leviMajorant_levi_unipotent`: its value at `ι(m) u k` (`u ∈ U_B`, `k ∈ K`) is
  `∏_i |det m_i|_F^{Re s_i + ρ_i}`, the majorant of exponent `λ = Re s` and `c₀ = 0` in
  `IntertwiningMajorantIntegrabilityFor` (module `UnnormalizedExistenceInputs`).

## Linearity

- `TensorDatum.continuous_toFun`, `rightShift_sum_smul`, `TensorDatum.eval_sum_smul`: the
  functional of a tensor datum is linear on finite combinations of continuous functions.

## The bound

- `exists_norm_coefficientFunction_le`: let the measures `μK i` on the compact blocks be finite
  (and σ-finite). Given the bound (iii) of the bridge statement and
  expansions `slice B s f k = ∑_a f(x_a k) (E a).toFun`,
  `leviPullback σ (slice σB s' g k) = ∑_b g(x'_b k) (E' b).toFun` on `K`, there is `C` with
  `‖Ψ(z)‖ ≤ C · leviMajorant κ s z` whenever `w z = u k'` with `u ∈ U_{σB}` and `k' ∈ K`. Then the
  value of `g` at `w z` is its value at `k'`, a combination of the `(E' b).toFun` with
  coefficients `g(x'_b k')`, bounded on `K`; the coefficients `f(x_a κ(z))` are bounded; and each
  `‖(E a).eval (R(m(z)⁻¹) (E' b).toFun)‖` is at most `(E a).bound (E' b)`
  (`TensorDatum.norm_eval_rightShift_le`).
- `integrable_forward_of_le`: if `Ψ` is continuous with this bound and
  `x ↦ leviMajorant(w⁻¹ n(x))` is integrable for the product of an additive Haar measure `μF`
  on `F`, then `(k, x) ↦ Ψ(w⁻¹ n(x) w k)` is integrable for any finite measure on `K` times
  that product measure: `w (w⁻¹ n(x) w k) = n(x) (w k)` with
  `n(x) ∈ U_{σB}`, and the majorant at `w⁻¹ n(x) w k` equals its value at `w⁻¹ n(x)`.

## Mathematical content

The unitarity of the blocks bounds the pairing of a value of `g` at a point of `K` with any right
Levi translate of a value of `f` uniformly, so at the forward points `Ψ` is dominated by the
absolute value of the inducing character, whose intertwining integral converges in the cone
`Re(s_i − s_j) > c`, `(i, j) ∈ inv(σ)`.
