# The Weyl discriminant near a semisimple element of `GL_n`

This module states and proves `WeylDiscriminantExpComparisonStatement`. The statement bounds the
Weyl discriminant of `GL_n(F)` near a semisimple element `s` by Harish-Chandra's Lie-algebra
discriminant of the centralizer of `s`, in exponential coordinates.

## Statement

`Langlands.BaseChange.WeylDiscriminantExpComparisonStatement.{u}` quantifies over the following
data:

- a nonarchimedean local field `F : Type u` of characteristic zero;
- `n : ℕ` and `s ∈ GL_n(F)` (`GeneralLinear n F`);
- an algebra automorphism `α` of `M_n(F)` with `α X = s X s⁻¹` for all `X`, semisimple as an
  `F`-linear map.

Let `S = adjointFixedAlgebra α` be the centralizer of `s` in `M_n(F)`. It carries the subspace
topology of `M_n(F)`, and the statement gives it the topological-ring structure derived from
its topological-semiring structure. This is the topology in which `NormedSpace.exp` on `S` is
taken. The conclusion is:

> There are a neighbourhood `V` of `0` in `S` and a real number `C` such that for every
> `Z ∈ V` and every `g ∈ GL_n(F)` with `g = exp(Z) s` in `M_n(F)`,
> `|D(g)|_F ≤ C |η_S(Z)|_F`.

The notation is as follows.

- `D(g) = weylDiscriminant g` is the coefficient of `t^n` in `det(t - (Ad g - 1))`, with
  `Ad g` the conjugation `X ↦ g X g⁻¹` on `M_n(F)` (module
  `Langlands.BaseChange.WeylIntegrationData`).
- `η_S(Z) = adjointEta F Z` is the coefficient of `t^ℓ` in `det(t - ad Z)` on `S`. Here `ℓ` is
  the rank of `S` as a Lie algebra under the commutator (module
  `Langlands.HarmonicAnalysis.UnitConjugation.RegularSet`).
- `|·|_F` is `LocalField.residueNormalizedAbsoluteValue F`, the normalized absolute value,
  under which a uniformizer has absolute value `q⁻¹`.

`weylDiscriminantExpComparison` proves the statement. It applies
`CompactCharacterBound.exists_weylDiscriminant_exp_le`, which has the same hypotheses and
conclusion.

## Conventions and origin

The two discriminants follow Harish-Chandra, *Admissible invariant distributions on reductive
p-adic groups* (notes by DeBacker and Sally, 1999):

- §17, printed p. 75, defines `D_G(x)` as the coefficient of `t^ℓ` in `det(t - Ad(x) + 1)`
  with `ℓ = rank G`. For `GL_n` the rank is `n`. The Library's `lieAlgebraRank_generalLinear`
  gives `lieAlgebraRank F (M_n(F)) = n`.
- The Introduction, printed p. 2, defines `η(X)` as the coefficient of `t^ℓ` in
  `det(t - ad X)` on the Lie algebra.

In the proof of local boundedness of `|D_G|^{1/2} Θ_π` (Theorem 16.3, printed p. 75), a
semisimple element `γ` is approached through `γ exp Y` with `Y` small in the centralizer `m` of
`γ`. Local boundedness of `|η_m|^{1/2}` times a Lie-algebra density on `m` (Theorem 4.4 (3),
printed pp. 2 and 31) then needs the comparison `|D_G(γ exp Y)| ≤ C |η_m(Y)|` for small `Y`.
The notes do not write this comparison out. This module proves it for `G = GL_n(F)`, with
`exp(Z) s` in place of `γ exp Y`. The two agree because `exp Z` commutes with `s`.

## Proof

Write `ℓ = rank M_n(F) = n`, `q = (1 - α) M_n(F)`, and `Ad g - 1 = conjugationSubOne F g`.

### Algebraic identity

`conjugationSubOne_charpoly_coeff` holds for any finite-dimensional algebra `A` over an
infinite field. Let `v ∈ A^α` with inverse `w ∈ A^α`, and let `g = v s`. Then
`(Ad g - 1) Y = v α(Y) w - Y`, which commutes with `α`. So `Ad g - 1` preserves the
decomposition `A = A^α ⊕ q` (`isCompl_adjointFixedAlgebra_range`). On `A^α` it equals
`ad(v - 1) ∘ R_w`, where `R_w` is right multiplication by `w`; these two maps commute. The
multiplicity of `0` in `det(t - ad(v - 1))` on `A^α` is at least `ℓ`
(`lieAlgebraRank_le_natTrailingDegree_charpoly_fixed`). Three steps follow:

1. `charpoly_eq_mul_restrict` splits `det(t - (Ad g - 1))` into the factors on `A^α` and on
   `q`.
2. `coeff_mul_of_le_natTrailingDegree` shows that the `t^ℓ` coefficient of the product is the
   `t^ℓ` coefficient of the first factor times the constant term of the second.
3. `charpoly_mul_coeff_of_commute` gives the `t^ℓ` coefficient on `A^α` as the `t^ℓ`
   coefficient of `det(t - ad(v - 1))` times `det(R_w|_R)`, for an `R_w`-invariant subspace
   `R`.

### Bound

`exists_conjugationSubOne_coeff_le` fixes `K` and treats `‖v‖, ‖w‖ ≤ K`. Then `R_w` and
`(Ad g - 1)|_q` are bounded by constants depending only on `K` and `s`. The norm on `A` is any
algebra norm. `residueNormalizedAbsoluteValue_det_le_max` bounds the absolute values of their
determinants uniformly. The result is
`|D-coefficient of g|_F ≤ C₁ |coefficient of t^ℓ in det(t - ad(v - 1))|_F`.

### Exponential coordinates

`exists_weylDiscriminant_exp_le` gives `M_n(F)` the norm of
`Langlands.BaseChange.FiniteAlgebraAnalyticNorm`. That norm is ultrametric, complete, and
induces the topology of `M_n(F)`. The proof takes `V` to be a small ball in `S` and argues as
follows.

- `S` is finite-dimensional over the complete field `F`, hence complete, so the exponential
  series converges in `S` on a small ball. For `Z ∈ V`, `exp Z` and `exp(-Z)` are inverse in
  `S` with norm at most `max(‖1‖, 1)` (`exists_norm_exp_le` and
  `NormedSpace.exp_add_of_commute_of_mem_ball`). The bound above
  applies with `v = exp Z` and `w = exp(-Z)`.
- `ad(exp Z - 1) = ad(exp Z)` on `S`. By `charpoly_coeff_fixed_eq_adjointEta_or_eq_zero`, the
  coefficient of `t^ℓ` in `det(t - ad(exp Z))` on `S` is `η_S(exp Z - 1)` or `0`.
- By `exists_adjointEndomorphism_exp_factorization`, `ad(exp Z) = ad Z ∘ Φ` with `Φ` commuting
  with `ad Z` and `‖Φ Y‖ ≤ ‖c‖ ‖Y‖`. Then `charpoly_mul_coeff_of_commute` gives
  `η_S(exp Z - 1) = η_S(Z) det(Φ|_R)`, and `|det(Φ|_R)|_F ≤ max(1, |c|_F)^(dim S)`.

Together these give `|D(g)|_F ≤ C₁ max(1, |c|_F)^(dim S) |η_S(Z)|_F`.
