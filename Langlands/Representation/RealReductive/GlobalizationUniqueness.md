# Uniqueness of the unitary globalization

Module: `Langlands.Representation.RealReductive.GlobalizationUniqueness`.

Setting. `R : RealReductiveGroup 𝔸 G` is a linear real reductive group with
`K = R.maximalCompact`, `𝔤 = R.lieAlgebra`. `(ρ, π)` is an admissible `(𝔤_ℂ, K)`-module on `V`
and `b : InvariantPositiveForm ρ` is skew under `𝔤`. The module proves the uniqueness half of
`UnitaryGlobalizationStatement`. Any two unitary globalizations `(H₁, e₁)` and `(H₂, e₂)` of
`(ρ, π, b)` (`IsUnitaryGlobalization`) are related by a unitary isomorphism `U` with
`U H₁(g) = H₂(g) U` for all `g ∈ G` and `U (e₁ x) = e₂ x` for all `x ∈ V`.

Wallach (*Real Reductive Groups I*, Theorem 3.4.11, printed pp. 85–86) proves that two
irreducible unitary representations are unitarily equivalent if and only if they are
infinitesimally equivalent. An invertible `(𝔤, K)`-map `A` between the `K`-finite vectors
satisfies `A*A = c` by Schur's lemma, and `c^{-1/2} A` extends to a unitary `K`-intertwiner `T`.
Using the analyticity of `K`-finite vectors (3.4.9–3.4.10), `T` intertwines `π(exp X)` on
`K`-finite vectors, and `G = K G⁰` gives the equivalence on all of `G`. The proof here needs no
irreducibility. The two inner products agree with `b` on `V`, so the identity of `V` extends to a
unitary isomorphism. Intertwining along each one-parameter subgroup `t ↦ exp (tX)` follows from a
derivative recursion: the difference `D(s) u` of the two orbits satisfies
`D'(s) u = D(s) (π(1 ⊗ X) u)` and `D(0) = 0`, and the factorial bound forces `D = 0`. Together with
intertwining on `K`, the Cartan decomposition `G = exp(𝔭) K` then gives intertwining on all of
`G`, which need not be connected.

## Main results

- `norm_eq_of_inner_self_eq`: vectors (possibly in different inner product spaces) with equal
  `⟪x, x⟫` have equal norms. `HilbertRepresentation.norm_action_of_isUnitary`: a unitary Hilbert
  representation preserves norms.
- `hasDerivAt_action_exp_smul`: if `z` is the Lie derivative of `y` along `X` in a Hilbert
  representation `H`, then `t ↦ H(exp (tX)) y` has derivative `H(exp (sX)) z` at every `s`.
- `harishChandraMap H e : V →ₗ[ℂ] H.Space`, `x ↦ e x`, for a linear isomorphism
  `e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet` (`harishChandraMap_apply`).
  `denseRange_harishChandraMap`: its range is dense.
- For `h : IsUnitaryGlobalization R ρ π b H e`: `h.inner_harishChandraMap` (inner products are
  `b`), `h.action_harishChandraMap` (`H(k) (e x) = e (ρ(k) x)`), and
  `h.hasLieDerivativeFrechet` (`e (π(1 ⊗ X) x)` is the Lie derivative of `e x` along `X`).
- `exists_unitary_intertwiner hGK hadm hb H₁ H₂ e₁ e₂ h₁ h₂`: the uniqueness statement.

## Proofs

- `hasDerivAt_action_exp_smul`. At `s = 0` the slope of `t ↦ H(exp (tX)) y` is the difference
  quotient in `HasLieDerivativeFrechet` (`R.exp_zero`). At general `s`,
  `H(exp (tX)) y = H(exp (sX)) H(exp ((t - s)X)) y` (`R.exp_add_smul`). Apply the continuous
  operator `H(exp (sX))`.
- `denseRange_harishChandraMap`: the range of `harishChandraMap H e` is the Harish-Chandra
  space, dense by `dense_harishChandraSpace`.
- `h.hasLieDerivativeFrechet`: `e x` is smooth, so it has the Lie derivative
  `lieDerivativeFrechet R H.toFrechet X (e x)` (`mem_smoothVectorsFrechet_iff` with the empty
  word). This equals `e (π(1 ⊗ X) x)` by the third condition of `IsUnitaryGlobalization`.
- `exists_unitary_intertwiner`. Write `jᵢ = harishChandraMap Hᵢ eᵢ`.
  1. Both `jᵢ` carry `b` to the inner product, so `‖j₂ x‖ = ‖j₁ x‖`. Both ranges are dense.
     Mathlib's `LinearEquiv.extendOfIsometry` (applied to the identity of `V`) gives a linear
     isometric equivalence `U : H₁ ≃ₗᵢ H₂` with `U (j₁ x) = j₂ x`.
  2. Factorial bound. `UnitaryCompletion.exists_factorialBound` gives `c > 0` and the bound
     `FactorialBound` for the words in the operators `π(1 ⊗ Y)` in the norm of the completion of
     `(V, b)`. Those norms equal the norms of the images under `j₂`
     (`FormCompletion.inner_embed`), so the same bound holds with `j₂`.
  3. One-parameter subgroups. Fix `X ∈ 𝔤`. Put
     `D(s) u = U (H₁(exp (sX)) (j₁ u)) - H₂(exp (sX)) (j₂ u)`. By `hasDerivAt_action_exp_smul` and
     the Lie derivatives of the `jᵢ u`, `D'(s) u = D(s) (π(1 ⊗ X) u)`. Also `D(0) = 0` and,
     by unitarity, `‖D(s) u‖ ≤ 2 ‖j₂ u‖`.
     `OperatorExp.eq_zero_of_hasDerivAt_op_global` gives `D(1) = 0`:
     `U H₁(exp X) j₁ u = H₂(exp X) j₂ u`.
  4. Every `g ∈ G` is `exp Y · k` with `Y ∈ 𝔭`, `k ∈ K`
     (`GlobalizationGroupLaw.exp_polarPart_mul`). With `Hᵢ(k) jᵢ u = jᵢ (ρ(k) u)` and step 3,
     `U H₁(g) j₁ u = H₂(g) U j₁ u`.
  5. Both sides of `U H₁(g) y = H₂(g) U y` are continuous in `y` and agree on the dense range
     of `j₁`, so they agree everywhere (`DenseRange.induction_on`).
