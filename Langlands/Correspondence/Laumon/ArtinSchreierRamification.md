# Ramification of the Artin–Schreier–Lang extension `u^q − u = c/t`

Let `k₀` and `k` be finite fields with `Algebra k₀ k` and `q = Nat.card k₀`, and let `c ∈ k`
be nonzero. Let `F` be a field extension of `X = LaurentSeries k`, with `X` carrying the
Library's `Langlands.LocalField.Laurent.valuativeRel k`. Suppose `x ∈ F` satisfies
`x^q − x = c/t`, where `c/t = HahnSeries.single (-1) c`, and that every element of `F` is a
polynomial over `X` in `π = x⁻¹` (hypothesis `hgen`). This module computes the lower and upper
ramification groups of `F/X`: `G_1` is the whole group, `G_2 = 1`, `φ(1) = 1`, `G^1` is the
whole group and `G^v = 1` for `v > 1`. So the only upper break is `1`. This is the analogue,
for the Lang polynomial `X^q − X` and a pole of order one, of Serre, *Local Fields*, IV §2,
Exercise 5, p. 72: for `y` of valuation `−n` with `p ∤ n` (and `n < p e_K/(p − 1)`, a
condition that is void in characteristic `p`), `X^p − X = y` defines a cyclic extension of
degree `p` with `G_n = G` and `G_{n+1} = 1`. The computation follows the pole
computation of the Markdown page of `Langlands.Correspondence.Laumon.ArtinSchreierBreak`.
Valuations are multiplicative, with values in `ValueGroupWithZero F`; `t` has valuation `< 1`.
All declarations are in the namespace `Langlands.Henniart.Laumon`.

## Expansions in powers of `π` (section `Expansion`)

Here `K ⊆ F` is any subfield and `π ∈ F` has valuation `γ`, `0 < γ < 1`. Every nonzero
`a ∈ K` is assumed to have valuation a power `γ^(q n)`. Under these hypotheses:

- `valuation_term_eq_zpow`: a term `a π^i` with nonzero coefficient `a`, where
  `v(a) = γ^(q n)`, has valuation `γ^(q n + i)`. A zero term has valuation `0`, which is no
  power of `γ`.
- `valuation_term_ne`: terms `a π^i` and `b π^j` with nonzero coefficients `a, b` and distinct
  exponents `i ≠ j` below `q` have distinct valuations (compare the exponents modulo `q`). So
  the nonzero terms of `Σ_{i<q} a_i π^i` have pairwise distinct valuations; zero terms may
  share the valuation `0`.
- `exists_valuation_sum_eq`: if at least one coefficient `a_i` with `i < q` is nonzero, the
  valuation of `Σ_{i<q} a_i π^i` is the largest valuation among its nonzero terms (Mathlib's
  `Valuation.map_sum_eq_of_lt`, with zero terms of valuation `0` below the maximum), and it
  bounds the valuation of every term. `exists_valuation_sum_eq_zpow`: a nonzero such sum has
  valuation an integral power of `γ`. `valuation_coeff_le_one`: if the sum is integral, every
  coefficient `a_i` with `i < q` is integral.

## Laurent series (section `Laurent`)

- `valuation_eq_one_of_pow_eq_one`: a valuation is `1` on roots of unity;
  `valued_single_neg_one`: for `k` finite and `c ≠ 0`, `c/t` has `t`-adic valuation
  `exp 1` (the constant `c` is a root of unity).
- `valuation_algebraMap_le_iff`, `valuation_algebraMap_lt_iff`, `valuation_algebraMap_eq_iff`:
  for a `ValuativeExtension` `F` of `X`, images of Laurent series compare as in `X`
  (`LocalField.Laurent.vle_iff`).
- `exists_valuation_algebraMap_eq_zpow`: if `v(s) = exp 1`, every nonzero Laurent series has
  extension valuation an integral power of `v(s)`.

## The root (section `Root`)

- `laurentConstMap k₀ k F : k₀ →+* F` embeds `k₀` through the constant Laurent series.
- `root_ne_zero`: `x ≠ 0`. `exists_algEquiv_root_eq_add`: every `σ ∈ Gal(F/X)` has
  `σ x = x + a` for some `a ∈ k₀` (`Langlands.FieldTheory.exists_eq_sub_of_pow_card_sub_eq`).
- `exists_eq_sum_inv_root_pow`: under `hgen`, every `y ∈ F` is `Σ_{i<q} a_i π^i`. Dividing
  `x^q − x = s`, `s = c/t`, by `s x^q` shows that `π` is a root of the monic polynomial
  `X^q + s⁻¹ X^(q−1) − s⁻¹` of degree `q`. Reduce the polynomial of `hgen` modulo it
  (Mathlib's `aeval_modByMonic_eq_self_of_root`).
- `one_lt_valuation_algebraMap_single`, `one_lt_valuation_root`: `v(c/t) > 1`, hence `v(x) > 1`
  (otherwise `x^q − x` would be integral); `valuation_root_pow`: `v(x)^q = v(c/t)`, since
  `v(x^q) > v(x)`. So `0 < v(π) < 1` (`valuation_inv_root_pos`, `valuation_inv_root_lt_one`).
- `valuation_algebraMap_eq_inv_root_zpow`: every nonzero Laurent series has valuation a power
  of `v(π)^q`. With the expansion results this gives `valuation_le_of_lt_one`: under `hgen`, an
  element of valuation `< 1` has valuation at most `v(π)`.
- `valuation_laurentConstMap`, `valuation_laurentConstMap_le_one`: nonzero constants of `k₀`
  have valuation `1`.
- For `σ x = x + a`: `valuation_algEquiv_inv_root` (`v(σπ) = v(π)`), `algEquiv_inv_root_sub`
  (`σπ − π = −a π σ(π)`) and `valuation_algEquiv_inv_root_sub` (`v(σπ − π) = v(a) v(π)²`).
- `valuation_algEquiv_sub_le`: under `hgen`, for integral `y`,
  `v(σ y − y) ≤ v(σπ − π)`. Write `y = Σ b_i π^i` with integral `b_i`
  (`valuation_coeff_le_one`) and use `σπ^i − π^i = σπ^(i−1)(σπ − π) + (σπ^(i−1) − π^(i−1))π`
  by induction on `i`.

## Lower and upper groups (section `Lower`)

The maximal ideal is that of the valuation ring `(valuation F).integer`:

- `mem_maximalIdeal_pow_of_le`: an integral `y` with `v(y) ≤ v(π)^n` lies in `𝔪^n`, as
  `y = π^n (y x^n)`.
- `valuation_le_of_mem_maximalIdeal_pow`: under `hgen`, every element of `𝔪^n` has valuation
  at most `v(π)^n`; by `valuation_le_of_lt_one`, `𝔪` is the principal ideal of `π`.

For `T : LocalField.TopologicalData X F`, the Library's lower groups
`lowerRamificationGroup T X i` consist of the `σ` with `σ y − y ∈ 𝔪^(i+1)` for all integers `y`
(`mem_lowerRamificationGroup`). `integerAutomorphism_coe` says that the action on the integers
is the restriction of `σ`.

- `lowerRamificationGroup_one_eq_top`: `G_1` is the whole group, since
  `v(σ y − y) ≤ v(σπ − π) = v(a) v(π)² ≤ v(π)²`.
- `lowerRamificationGroup_two_eq_bot`: `G_2 = 1`. If `a = 0`, then `σ` fixes `π`, which
  generates `F`, so `σ = 1`. If `a ≠ 0`, then `v(σπ − π) = v(π)² > v(π)³`, so `σπ − π ∉ 𝔪³`.
- `herbrandPhi_one_eq_one` (with `F/X` finite): `φ(1) = 1`. By the Library's
  `herbrandPhi_floor`, `φ(1) = |G_1| / |G_0|`, and `G_0 = G_1` is the whole group.
- `upperRamificationGroup_one_eq_top`: `G^1 = G^{φ(1)} = G_1` is the whole group
  (`upperRamificationGroup_phi`).
- `upperRamificationGroup_eq_bot_of_one_lt`: for `v > 1`, `ψ(v) > ψ(φ(1)) = 1`, as Herbrand's
  `ψ` is strictly increasing. Then `G^v = G_{⌈ψ(v)⌉} ≤ G_2 = 1`
  (`upperRamificationGroup_eq_lower`).

## Source

- Serre, *Local Fields*, `serre-1979-local-fields`, SHA-256
  `109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`, Chapter IV, §2,
  Exercise 5, p. 72 (the lower groups of an Artin–Schreier extension), and §3, pp. 73–76
  (Herbrand's functions and the upper numbering).

The module imports `Langlands.LocalFactor.Ramification.Herbrand.GeneralFinite`,
`Langlands.LocalField.LaurentSeries` and `Langlands.FieldTheory.FiniteFieldLangKernel`.
