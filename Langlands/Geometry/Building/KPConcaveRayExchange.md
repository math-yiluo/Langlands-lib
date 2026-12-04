# Opposite-ray exchange at concave depths with a positive ray sum

Let `B` be building data for a connected reductive group `G` over `K = F^ur` in which the
centralizer `Z` of the maximal split torus is a torus, `x` a point of the apartment and `f : X^*(S) → ℝ̃` concave on `Φ ∪ {0}`. Write
`U(a) = U_{a,x,f(a)}`, `D(a)` for the doubled-root term `U_{2a,x,f(2a)}` (trivial if `2a` is not
a root), `P(a) = depthRootBlock x f a` for the block they generate, and `Z_{f(0)}` for the image
of the minimal congruent torus filtration at depth `f(0)` (`depthTorusImage`).

## Results

For a root `a` with `0 < f(a) + f(-a)`:

- `depthFiltration_mul_opposite_subset_of_pos`: `U(a) U(-a) ⊆ U(-a) Z_{f(0)} U(a)`.
- `depthDoubleFiltration_mul_opposite_subset_of_pos`: `D(a) U(-a) ⊆ U(-a) Z_{f(0)} P(a)`.
- `depthFiltration_mul_opposite_double_subset_of_pos`: `U(a) D(-a) ⊆ P(-a) Z_{f(0)} U(a)`.

If `2a` is not a root, or `0 < f(2a) + f(-2a)`:

- `depthDoubleFiltration_mul_opposite_double_subset_of_pos`: `D(a) D(-a) ⊆ D(-a) Z_{f(0)} D(a)`.

Under both conditions:

- `depthRootBlock_mul_opposite_subset_of_pos`: `P(a) P(-a) ⊆ P(-a) Z_{f(0)} P(a)`.

No positivity of `f(0)` and no nonnegativity of `f` is assumed. Two supporting results are
public: `minimalCongruentTorusFiltration_le_depthTorusFiltration_of_le` compares the minimal
congruent torus filtration at a real depth `r` with the augmented torus filtration at any
`d ≤ r`. `exists_rayCoordinates_at_values` gives the rank-one coordinates of a product `u v` of
nontrivial elements of opposite root groups with values `t, s` and `t + s > 0`: the factors of
`v' z u'` have values at least `s` and `t`, and the torus factor `z` lies at depth `t + s`, or at
depth `2(t + s)` if `u` lies in the doubled root group. It comes from
`exists_rankOne_factorization` and the commutator-friendliness of the minimal congruent torus
filtration.

## Proofs

**Ordinary exchange.** Take nontrivial `u ∈ U(a)` and `v ∈ U(-a)` with values `t` and `s`, so
`f(a) ≤ t` and `f(-a) ≤ s`. Then `0 < f(a) + f(-a) ≤ t + s`, and the rank-one coordinates give
`u v = v' z u'` with `v' ∈ U_{-a,x,s} ⊆ U(-a)`, `u' ∈ U_{a,x,t} ⊆ U(a)` and `z` at depth `t + s`.
Concavity at `a + (-a) = 0` gives `f(0) ≤ f(a) + f(-a) ≤ t + s`, so `z ∈ Z_{f(0)}`.

**Doubled–ordinary exchange.** Let `u ∈ D(a)` have value `r` in the doubled root group, so
`f(2a) ≤ r`. Then `u ∈ U_{a,x,r/2}`, and `u` has some value `t ≥ r/2` as an element of the root
group of `a`. Let `v ∈ U(-a)` have value `s ≥ f(-a)`. Concavity at `2a + (-a) = a` gives
`f(a) ≤ f(2a) + f(-a)`, hence

`f(a) + f(-a) ≤ f(2a) + 2 f(-a) ≤ 2t + 2s`,

and `0 < f(a) + f(-a)` forces `t + s > 0`. The rank-one coordinates give `u v = v' z u'` with `z`
at depth `2(t + s)`. Concavity at `2a + (-2a) = 0` and `(-a) + (-a) = -2a` gives
`f(0) ≤ f(2a) + 2 f(-a) ≤ 2(t + s)`, so `z ∈ Z_{f(0)}`. The difference formula for a doubled
input, `rankOne_double_positive_difference`, puts `u' u⁻¹` in `U_{a,x,2t+s}`. Since
`f(a) ≤ f(2a) + f(-a) ≤ 2t + s`, this lies in `U(a)`, and `u' = (u' u⁻¹) u` lies in the block
`P(a)`.

**Ordinary–doubled exchange.** Apply the doubled–ordinary exchange on the ray of `-a` to
`v⁻¹ u⁻¹` and invert the result.

**Doubled–doubled exchange.** If `2a` is a root, this is the ordinary exchange at the root `2a`,
whose ray sum is `f(2a) + f(-2a) > 0`. Otherwise both doubled terms are trivial.

**Block exchange.** The four constituent exchanges combine by `twoFactorBlockExchange`, using
the set product decomposition `coe_depthRootBlock_eq_mul` and the normalization of the blocks
by `Z_{f(0)}` (`depthTorusImage_le_normalizer_depthRootBlock`).

The proofs adapt those of `depthRootBlock_mul_opposite_subset` in `KPConcaveRankOneExchange`,
which assumes `0 < f(0)`. There, `0 < f(0)` serves only to make the valuation sum `t + s`
positive. Here this follows from `0 < f(a) + f(-a)`, and for the doubled–doubled pair from
`0 < f(2a) + f(-2a)`, while the torus bound uses concavity at `0` as before. If `0 < f(0)`,
concavity gives `0 < f(0) ≤ f(a) + f(-a)`, and, when `2a` is a root, also
`0 < f(0) ≤ f(2a) + f(-2a)`; so the hypotheses here are weaker.

When `2a` is a root and `f(2a) + f(-2a) = 0` while `f(a) + f(-a) > 0`, only the three ordinary
and mixed constituent exchanges above are proved, and no exact exchange of the full blocks is
claimed. It can fail, for instance in type BC₁ with `f(±a) = 1` and `f(0) = f(±2a) = 0`.

## Origin

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Lemma 7.3.11 and its proof,
printed pp. 249–250 (PDF pp. 280–281), for the case `f(a) + f(-a) > 0` (and
`f(2a) + f(-2a) > 0` for multipliable `a`), based on the rank-one calculation of
Proposition 7.1.1, printed pp. 237–238 (PDF pp. 268–269).
