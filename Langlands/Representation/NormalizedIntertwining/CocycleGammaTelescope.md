# Telescoping an unnormalized intertwiner against its opposite

## Length-additive products

Let `σ` and `τ` be block permutations whose inversion counts add,
`ℓ(τσ) = ℓ(τ) + ℓ(σ)`, and let the blocks be irreducible and admissible.
`unnormalizedCleared_of_length_additive` shows that self-dual unnormalized
presentations `P` of `M(σ, π, ·)`, `Q` of `M(τ, σπ, ·)` and `R` of
`M(τσ, π, ·)` satisfy the cleared cocycle relation

`R.den(s) · Q.num(σs) ∘ P.num(s) = P.den(s) · Q.den(σs) · R.num(s)`

at every parameter `s`.

The proof follows the unnormalized part of `cocycleAt_of_length_additive`
(`CocycleReduction`). On a common convergence region where all three
presentations are regular, their values are the convergent intertwining
integrals. These compose by `integralCocycle`, through the
`IntegralCocycleStatement` hypothesis: the inversions of `τσ` are those of `σ`
together with the transported inversions of `τ`. `cleared_of_value_comp`
clears the denominators there. The region is open, and it is nonempty because
the regular sets are open and dense. `comp_eq_of_eqOn_open` then continues the
cleared identity to all parameters.

`unnormalizedValue_of_length_additive` states the same relation for values,
`Q.value(σs) ∘ P.value(s) = R.value(s)`, at parameters where the three
presentations are regular. `unnormalized_value_of_eq_one` shows that a
self-dual presentation of a permutation equal to `1` is regular everywhere,
and that its value is the identity `inducedIdentity`. The inversion set is
empty, so the convergence condition holds at every parameter, and
`intertwiningIntegral_one` evaluates the integral.

## Inverse relations

For permutations with `ρσ = 1`, the proposition `InverseScalarOn σ ρ h π c`
says the following. For all self-dual presentations `P` of `M(σ, π, ·)` and
`Q` of `M(ρ, σπ, ·)`, there is a dense open set of parameters `s` where `P`
is regular at `s`, `Q` is regular at `σs`, and

`c(s) · Q.value(σs) ∘ P.value(s) = inducedIdentity π s h`.

`InverseScalarOn.congr` changes `ρ` to an equal permutation and `c` to a
function with the same values.

`inverseScalarOn_step` is one telescoping step. Let `t` satisfy `t t = 1`,
`ℓ(tw) = ℓ(t) + ℓ(w)` and `ℓ(w⁻¹t) = ℓ(w⁻¹) + ℓ(t)`. Suppose the relation
holds for `(w, w⁻¹ t t)` on `π` with scalar `c_w`, and for `(t, t)` on `wπ`
with scalar `c_t`. Then it holds for `(tw, w⁻¹t)` on `π` with scalar
`s ↦ c_w(s) c_t(ws)`. The proof chooses self-dual presentations, by the
existence hypothesis `UnnormalizedPresentationExistence`, of

- `M(w, π)`, `M(t, wπ)`, `M(t, twπ)` and `M(w⁻¹, ttwπ)`;
- `M(tt, wπ)`, whose value is the identity;
- `M(w⁻¹tt, wπ)`.

At a parameter in the intersection of the dense open sets from the two
hypotheses, pulled back along `s ↦ ws` where necessary, and of the regular
sets of the remaining presentations, three length-additive value identities
hold:

- `M(tw) = M(t) M(w)`;
- `M(w⁻¹t) = M(w⁻¹) M(t)`;
- `M(w⁻¹tt) = M(w⁻¹) M(tt)`.

So `M(w⁻¹t) M(tw) = M(w⁻¹) M(t) M(t) M(w)`. The scalar `c_t` turns the
middle pair `M(t) M(t)` into the identity `M(tt)`, and the scalar `c_w`
turns the remaining composite `M(w⁻¹tt) M(w)` into the identity. The
lemma `intertwining_telescope_algebra` carries out this bookkeeping for
abstract intertwining maps.

`inverseScalarOn_telescope` is the telescoped relation. Let
`κ i j : ℂ → ℂ` be given for indices `i, j`. Assume that for every `w` and
every adjacent pair `k, k + 1`, the relation holds for the transposition
`(k k+1)` on `wπ` with scalar `s' ↦ κ (w⁻¹ k) (w⁻¹ (k + 1)) (s'_k - s'_{k+1})`.
Then for all `σ` and `ρ` with `ρσ = 1`, the relation holds with scalar

`s ↦ ∏_{(i, j) ∈ inv(σ)} κ i j (s_i - s_j)`.

The proof is by induction on `ℓ(σ)`. If `ℓ(σ) = 0`, then `σ = ρ = 1`, and
both values are the identity. Otherwise `σ⁻¹` has a descent
`σ⁻¹(k + 1) < σ⁻¹(k)`. With `t = (k k+1)` and `w = tσ`, this gives
`σ = tw` and `ℓ(w) = ℓ(σ) - 1`, using `ℓ(w⁻¹) = ℓ(w)`. The induction
hypothesis applies to `(w, w⁻¹ t t)`. The inversions of `tw` are those of
`w` together with the single pair `(w⁻¹ k, w⁻¹ (k + 1))`, by
`permutationInversions_mul_of_length_additive`, so the scalars multiply to
the product over `inv(σ)`.
