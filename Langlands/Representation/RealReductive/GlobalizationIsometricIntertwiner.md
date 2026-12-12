# Isometric intertwiners out of a unitary globalization

Lean module: `Langlands.Representation.RealReductive.GlobalizationIsometricIntertwiner`.

## Setting

`R : RealReductiveGroup 𝔸 G` is a linear real reductive group with `K = R.maximalCompact` and
`𝔤 = R.lieAlgebra`. `(ρ, π)` is an admissible `(𝔤_ℂ, K)`-module on `V`
(`R.IsGKModule ρ π`, `IsAdmissibleGKModule ρ`), and `b : InvariantPositiveForm ρ` is a
`K`-invariant positive definite Hermitian form on `V` that is skew under `𝔤`:
`b(π(1 ⊗ Y) x, y) + b(x, π(1 ⊗ Y) y) = 0`. A unitary globalization `(H₁, e₁)` of `(ρ, π, b)`
(`IsUnitaryGlobalization R ρ π b H₁ e₁`) is a unitary Hilbert representation `H₁` of `G` with a
linear isomorphism `e₁` from `V` onto the smooth `K`-finite vectors of `H₁` carrying `b` to the
inner product, `ρ` to the action of `K` and `π(1 ⊗ Y)` to the derivative along `Y`.

## Result

`IsUnitaryGlobalization.exists_linearIsometry_intertwiner hGK hadm hb h₁ H₂ hH₂ j₂ hj₂ hj₂K hj₂L`:
let `H₂` be a second unitary Hilbert representation of `G`, in any carrier universe, and let
`j₂ : V → H₂` be a complex linear map such that

* `⟪j₂ x, j₂ y⟫ = b(x, y)` for all `x, y ∈ V`,
* `H₂(k) (j₂ x) = j₂ (ρ(k) x)` for all `k ∈ K`, and
* `j₂ (π(1 ⊗ Y) x)` is the derivative of `j₂ x` along `Y` in `H₂`
  (`HasLieDerivativeFrechet R H₂.toFrechet Y (j₂ x) (j₂ (π(1 ⊗ Y) x))`) for all `Y ∈ 𝔤`.

Then there is a linear isometry `U : H₁ → H₂` with `U H₁(g) = H₂(g) U` for all `g ∈ G` and
`U (e₁ x) = j₂ x` for all `x ∈ V`.

The map `j₂` need not be surjective onto anything; in the intended application `H₂` is a right
regular representation on an `L²` space and `j₂` sends a vector to the class of one of its matrix
coefficients.

## Proof

This is the argument of `exists_unitary_intertwiner` in
`Langlands.Representation.RealReductive.GlobalizationUniqueness`, with the second globalization
replaced by the map `j₂`, which is only an isometric embedding of `(V, b)`.

1. Write `j₁ = harishChandraMap H₁ e₁`. Both `j₁` and `j₂` carry `b` to the inner product, so
   `‖j₂ x‖ = ‖j₁ x‖` (`norm_eq_of_inner_self_eq`). The range of `j₁` is dense
   (`denseRange_harishChandraMap`), and Mathlib's `LinearMap.extendOfIsometry` extends
   `j₁ x ↦ j₂ x` to a linear isometry `U : H₁ → H₂`.
2. `UnitaryCompletion.exists_factorialBound` gives `c > 0` and a factorial bound
   (`FactorialBound`) for the words in the operators `π(1 ⊗ Y)` in the norm of the completion of
   `(V, b)`. These norms equal the norms of the images under `j₂` (`FormCompletion.inner_embed`),
   so the same bound holds for `j₂`.
3. Fix `X ∈ 𝔤` and put `D(s) u = U (H₁(exp sX) (j₁ u)) − H₂(exp sX) (j₂ u)`. By
   `hasDerivAt_action_exp_smul` and the derivative hypotheses on `e₁` and `j₂`,
   `D'(s) u = D(s) (π(1 ⊗ X) u)`; moreover `D(0) = 0` and, by unitarity of both
   representations, `‖D(s) u‖ ≤ 2 ‖j₂ u‖`. `OperatorExp.eq_zero_of_hasDerivAt_op_global` then gives
   `D(1) = 0`, that is `U H₁(exp X) j₁ u = H₂(exp X) j₂ u`.
4. Every `g ∈ G` is `exp Y · k` with `Y ∈ 𝔭` and `k ∈ K`
   (`GlobalizationGroupLaw.exp_polarPart_mul`). With `H₁(k) j₁ u = j₁ (ρ(k) u)`
   (`IsUnitaryGlobalization.action_harishChandraMap`), the hypothesis on `j₂` for `K`, and step 3,
   `U H₁(g) j₁ u = H₂(g) U j₁ u`.
5. Both sides of `U H₁(g) y = H₂(g) U y` are continuous in `y` and agree on the dense range of
   `j₁`, so they agree everywhere (`DenseRange.induction_on`).

## Source

The method is that of N. Wallach, *Real Reductive Groups I*, Academic Press, 1988, Theorem 3.4.11,
printed pp. 85–86 (unitary representations that are infinitesimally equivalent are unitarily
equivalent), which uses the analyticity of `K`-finite vectors to pass from the Lie algebra to the
group.
