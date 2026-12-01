# Uniform decay of coefficients of powers of operators with small eigenvalues

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.SpectralRecurrenceDecay`,
namespace `Langlands.HarishChandraSchwartz`. The module adds no definitions. Every
result has the form `∃ Q, 1 ≤ Q ∧ ∀ ...`. The integer `Q` depends only on a degree
or dimension bound and on an eigenvalue bound `θ < 1`, never on the operator. So
one `Q` serves a whole family of operators, for example the compressions at all
points of an orbit.

## Results

- `exists_pow_decay_of_roots_le d hθ0 hθ`. Let `p` be a monic polynomial of degree
  `d` whose roots have norm at most `θ`, with `p(T) x = 0`. Suppose
  `‖ℓ (T^m x)‖ ≤ M` for `m < Q (d + 1)`. Then
  `‖ℓ (T^n x)‖ ≤ 2^d M (1/2)^⌊n/Q⌋` for all `n`.
- `exists_pow_decay_of_eigenvalue_le D hθ0 hθ`: the same conclusion with `2^D`
  for an endomorphism `T` of a finite-dimensional space of dimension at most `D`
  whose eigenvalues have norm at most `θ`.
- `exists_pow_decay_two_of_eigenvalue_le D hθ0 hθ`: for two such endomorphisms
  `T₁, T₂`, which need not commute, a bound on the window `j, k < Q (D + 1)` gives
  `‖ℓ (T₂^n T₁^m x)‖ ≤ 4^D M (1/2)^⌊m/Q⌋ (1/2)^⌊n/Q⌋`.
- `exists_pow_decay_two_of_eigenvalue_le_mul D hθ0 hθ` is the same after
  normalizing by a scale `c > 0`. Suppose the eigenvalues of `T₁` and `T₂` have
  norm at most `c θ` and the window bound is `M c^{j+k}`. Then
  `‖ℓ (T₂^n T₁^n x)‖ ≤ c^{2n} · 4^D M (1/2)^⌊n/Q⌋ (1/2)^⌊n/Q⌋`.

## Proofs

`exists_pow_decay_of_roots_le`. The published `exists_pow_coeff_small` chooses `Q`
so that the polynomial `rootPowerPolynomial p Q`, whose roots are the `Q`-th powers
of the roots of `p`, has coefficients of degree `k < d` of norm at most
`(1/2)^{d-k}/d`. That polynomial annihilates `T^Q` on every `T^s x`
(`aeval_rootPowerPolynomial_eq_zero`). This gives a linear recurrence of order `d`
along each residue class `r + Q j`. The published `norm_le_of_linearRecurrence`
turns the window bound into the geometric bound.

`exists_pow_decay_of_eigenvalue_le` applies the previous result to
`X^{D - dim} · charpoly T`. This polynomial is monic of degree `D`. Its roots are
`0` and the eigenvalues (`Module.End.hasEigenvalue_iff_isRoot_charpoly`), and it
kills `T` by Cayley–Hamilton (`LinearMap.aeval_self_charpoly`).

`exists_pow_decay_two_of_eigenvalue_le` applies the one-operator bound twice. First
it is applied to `T₁` with the functionals `ℓ ∘ T₂^k`, for `k` in the window. Then
it is applied to `T₂` at the vector `T₁^m x`.

`exists_pow_decay_two_of_eigenvalue_le_mul` applies the two-operator bound to
`c⁻¹ T₁` and `c⁻¹ T₂`. An eigenvalue `μ` of `c⁻¹ T` gives the eigenvalue `c μ` of
`T`, so `‖μ‖ ≤ θ`. The coefficients scale by `c^{-(j+k)}`.

## Provenance

Internal. These are elementary consequences of Cayley–Hamilton and of the
published linear-recurrence estimate. They replace the uniform positive-part
estimate (4) in Waldspurger (2003), proof of VI.4.1, printed pp. 307–309, by a
spectral bound with constants uniform over a family of operators.
