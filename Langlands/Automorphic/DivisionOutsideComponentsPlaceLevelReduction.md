# The uniform level on `Ω` from local gamma factors

Module `Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelReduction`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. It proves that three propositions together imply
`DivisionOutsideComponentsPlaceLevelStatement`:

* `DivisionMemberGammaExistsStatement`: every irreducible summand of `L²([G'])` has a nonzero
  local gamma factor at every finite place, for every nontrivial additive character;
* `DivisionMemberGammaLevelStatement`: at a division or split place `w`, the orders at
  `q_w^(-s) = 0` of these gamma factors are bounded below, and a bound above on the order gives
  one open subgroup of `G'(E_w)` with nonzero fixed vectors in all such summands;
* `DivisionOutsideComponentsGammaComparisonStatement`: for two summands with the same components
  outside `Ω`, the products over `Ω` of the gamma factors agree up to a nonzero constant along
  large real `s`.

The proof is modelled on the order argument of the Corollary of Deligne–Kazhdan–Vignéras 1984,
B.1.e (printed p. 81), with gamma factors in place of `ε`-factors. The module does not prove the
three propositions.

| Declaration | Kind | Content |
| --- | --- | --- |
| `exists_eq_X_pow_natTrailingDegree_mul` | theorem | `p = X ^ natTrailingDegree p · p'` with `p'(0) ≠ 0` |
| `exists_eval_eq_zpow_orderAtZero_mul` | theorem | `R(x) = x ^ orderAtZero R · g(x)` for `x ≠ 0`, `g` continuous at `0`, `g(0) ≠ 0` |
| `tendsto_spectralPoint_atTop` | theorem | `q^(-t) → 0` as `t → ∞` for `q > 1` |
| `spectralPoint_add_one` | theorem | `q^(-(t + 1)) = q^(-t) · q⁻¹` |
| `prod_zpow_orderAtZero_sub_eq_one` | theorem | orders from a comparison of products |
| `sum_zpow_padicValNat_eq_zero` | theorem | the `ℓ`-adic valuation of `∏ q_w ^ d_w = 1` |
| `le_add_sum_of_sum_mul_sub_eq_zero` | theorem | the order bound at `v` |
| `divisionOutsideComponentsPlaceLevel_of_gamma` | theorem | the reduction |
| `DivisionOutsideComponentsPlaceLevelReductionStatement` | proposition | the reduction, as a proposition |
| `divisionOutsideComponentsPlaceLevelReduction` | theorem | the proposition holds |

The factorization at zero and the spectral limit are proved in [Orders at zero](DivisionGammaOrderAtZero.md).

## Library notation

`L²([G'])`, `R'`, `IsIrreducibleSubrepresentation`, `PlaceGroupPoints E G' (.inr v)` and
`AdelicGroupPoints.ofPlace` are as on the page of `DivisionOutsideComponentsPlaceLevelStatement`.
`IsMemberGammaFactor` and `orderAtZero` are defined in
`Langlands.Automorphic.DivisionMemberGammaFactor`, and `IsOutsideComponentsMember` (the three
hypotheses on `T` in the target statement) in
`Langlands.Automorphic.DivisionOutsideComponentsGammaComparisonStatement`.
`spectralPoint q s = q^(-s)`. For a finite place `w`, `q_w` is
`(CompletionPadic.topologicalData w).residueCardinality`.

## The theorem

`divisionOutsideComponentsPlaceLevel_of_gamma` has the hypotheses
`DivisionMemberGammaExistsStatement`, `DivisionMemberGammaLevelStatement` and
`DivisionOutsideComponentsGammaComparisonStatement`, and the conclusion
`DivisionOutsideComponentsPlaceLevelStatement`. It depends on the axioms `propext`,
`Classical.choice` and `Quot.sound` only.

The proposition `DivisionOutsideComponentsPlaceLevelReductionStatement` is this implication:

`DivisionMemberGammaExistsStatement → DivisionMemberGammaLevelStatement →
DivisionOutsideComponentsGammaComparisonStatement → DivisionOutsideComponentsPlaceLevelStatement`.

The theorem `divisionOutsideComponentsPlaceLevelReduction` proves it by applying
`divisionOutsideComponentsPlaceLevel_of_gamma`.

## The proof

Let the data of the target statement be given: `E`, `r`, `A`, `hG'`, `Ω` with every place of
`Ω` a division or split place, `s`, `χ`, `σ` irreducible, and `v ∈ Ω`. Write `n = r + 1`.

1. **Additive characters.** For every finite place `w`, `E_w` is a nonarchimedean local field
   (`FiniteCompletion.valuativeRel`, `FiniteCompletion.isNonarchimedeanLocalField`, module
   `Langlands.Global.FiniteCompletionLocalField`), so it has a unitary additive character
   `ψ_w ≠ 1` (`nonempty_unitaryAdditiveCharacter`, module
   `Langlands.HarmonicAnalysis.AdditiveCharacterExists`). One is chosen at every `w`. The residue
   cardinalities satisfy `q_w > 1` (`Langlands.PadicField.TopologicalData.residueCardinality_gt_one`,
   module `Langlands.LocalField.Normalization.Proof`).
2. **No member.** If no subspace satisfies the three hypotheses, `U = ⊤` works.
3. **A reference member.** Otherwise fix a member `T₁`. The existence statement gives nonzero
   gamma factors `gam₁ w` of `T₁` at every `w`. Part 1 of the level statement gives, for each
   `w ∈ Ω`, an integer `c_w` with `c_w ≤ orderAtZero gam` for every gamma factor `gam ≠ 0` of
   every irreducible summand at `w`.
4. **A prime at `v`.** Let `ℓ` be the least prime factor of `q_v` and `e_w = v_ℓ(q_w)` for every
   `w` (`padicValNat`). Then `e_w ≥ 0`, and `e_v ≥ 1` because `ℓ` divides `q_v`
   (`one_le_padicValNat_of_dvd`).
5. **The level.** Let `o₁_w = orderAtZero (gam₁ w)` and
   `N = o₁_v + ∑_{w ∈ Ω ∖ {v}} e_w (o₁_w − c_w)`. Part 2 of the level statement at `v` with this
   `N` gives an open subgroup `U` of `G'(E_v)`. This is the subgroup of the conclusion.
6. **Every member.** Let `T` be a member. The existence statement gives nonzero gamma factors
   `gam w` of `T`, and the comparison statement a constant `c ≠ 0` with
   `∏_{w ∈ Ω} gam w (q_w^(-t)) = c ∏_{w ∈ Ω} gam₁ w (q_w^(-t))` for large real `t`. With
   `o_w = orderAtZero (gam w)`:
   * `prod_zpow_orderAtZero_sub_eq_one` gives `∏_{w ∈ Ω} q_w ^ (o_w − o₁_w) = 1` in `ℚ`;
   * `sum_zpow_padicValNat_eq_zero` gives `∑_{w ∈ Ω} e_w (o_w − o₁_w) = 0`;
   * `le_add_sum_of_sum_mul_sub_eq_zero`, with the lower bounds `c_w ≤ o_w` and `c_w ≤ o₁_w`,
     gives `o_v ≤ N`.

   So part 2 of the level statement gives a nonzero `x ∈ T` fixed by `R'(ofPlace (.inr v) b)`
   for all `b ∈ U`.

### The auxiliary theorems

* `exists_eq_X_pow_natTrailingDegree_mul` factors a nonzero polynomial as `X ^ m · p'` with
  `m` its trailing degree and `p'(0) ≠ 0`, from Mathlib's
  `Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd` at the root `0`.
* `exists_eval_eq_zpow_orderAtZero_mul` applies this to the numerator and denominator of a
  nonzero rational function `R`, with cofactors `a` and `b`. With `g(x) = a(x) / b(x)`,
  `R(x) = x ^ orderAtZero R · g(x)` for every `x ≠ 0`, where `R(x)` is Mathlib's `RatFunc.eval`
  (the value of the numerator divided by that of the denominator, with division by `0` giving
  `0`). Since `b(0) ≠ 0`, `g` is continuous at `0` and `g(0) ≠ 0`. Away from `0`, `g` can have
  poles: for `R = 1 / (1 − X)`, `g(x) = 1 / (1 − x)`.
* `prod_zpow_orderAtZero_sub_eq_one`: let `X_w(t) = q_w^(-t)`, `d_w = o_w − o₁_w`,
  `P(t) = ∏_{w ∈ Ω} X_w(t) ^ d_w` and `G`, `G₁` the products of the cofactors `g_w`, `g₁_w`
  at `X_w(t)`. The hypothesis gives `P(t) = c G₁(t) / G(t)` for large `t`. Since `X_w(t) → 0`
  (`tendsto_spectralPoint_atTop`) and the cofactors are continuous at `0`, `P(t)` tends to `L = c ∏ g₁_w(0) / ∏ g_w(0) ≠ 0`. By
  `spectralPoint_add_one`, `P(t + 1) = P(t) · K` with `K = ∏_{w ∈ Ω} q_w ^ (−d_w)`, so
  `L K = L` by uniqueness of limits, and `K = 1`. Hence `∏_{w ∈ Ω} q_w ^ d_w = 1`, first in `ℂ`
  and then in `ℚ`.
* `sum_zpow_padicValNat_eq_zero` takes `padicValRat ℓ` of the product, by induction over the
  finite set (`padicValRat.mul`, `padicValRat.zpow`, `padicValRat.of_nat`).
* `le_add_sum_of_sum_mul_sub_eq_zero`: from `∑_{w ∈ Ω} e_w (o_w − o₁_w) = 0`,
  `e_v (o_v − o₁_v) = −∑_{w ≠ v} e_w (o_w − o₁_w) ≤ ∑_{w ≠ v} e_w (o₁_w − c_w) = S` with
  `S ≥ 0`. If `o_v > o₁_v`, then `o_v − o₁_v ≤ e_v (o_v − o₁_v) ≤ S` since `e_v ≥ 1`.
  In both cases `o_v ≤ o₁_v + S`.

### Implementation notes

The module makes `FiniteAlgebraUnits.groupScheme` locally irreducible and declares local
instances `IsAffine` and `Smooth` for it (from `FiniteAlgebraUnits.groupScheme_isAffine` and
`FiniteAlgebraUnits.groupScheme_smooth`), so that elaboration does not unfold the group scheme.
The main proof destructs the existential hypotheses with `Exists.elim`: destructuring the
hypothesis that a member exists with `obtain` exceeds the default heartbeat limit.

## Comparison with the source

DKV prove the Corollary of B.1.e (printed p. 81) from their Lemma (printed p. 80). The Lemma
says that two automorphic representations with the same `L`- and `ε`-factors outside a finite
set `S` of finite places have the same products over `S` of their `L`-factors and of their
`ε`-factors.
The proof of the Corollary starts from the equality of the `ε`-factors: for each prime `p`, it
gives a relation `∑_{v | p} n_v m'_v = ∑_{v | p} n_v m_v` between the exponents `m_v`, `m'_v` of
`q_v^{-s}` in the `ε`-factors, with `q_v = p^{n_v}`. The exponents are bounded below, so they take
finitely many values. The proof here follows the same route, with these differences:

* it compares the gamma factors, not the `ε`-factors. The relation used is the analogue of DKV's
  relation for the orders `o_w` of the gamma factors at `q_w^(-s) = 0`. By the page of
  `DivisionMemberGammaFactor`, `o_w` is the `ε`-exponent `m_w` plus the degree of the polynomial
  `L(s, π̃_w)⁻¹` in `q_w^(-s)`, where `π̃_w` is the contragredient of the component at `w`. The
  level statement bounds these orders and gives the fixed vectors in terms of them;
* the relation is derived from the comparison along large real `s`, by the limit argument of
  `prod_zpow_orderAtZero_sub_eq_one`, and not from the algebraic independence of the functions
  `s ↦ q^(-s)`;
* the relation is the `ℓ`-adic valuation of `∏_{w ∈ Ω} q_w ^ (o_w − o₁_w) = 1` for one prime
  `ℓ` dividing `q_v`. Its weight `e_w = v_ℓ(q_w)` is DKV's weight `n_w` for `w` above `ℓ` and `0`
  otherwise, so it has the form of DKV's relation at `ℓ`, with the orders `o_w`, `o₁_w` in place
  of the `ε`-exponents;
* it bounds the order at the one place `v` relative to a fixed reference member, which is what
  the target statement needs.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3` (printed page =
  PDF page − 4). B.1.e, printed p. 80: the Lemma. Printed p. 81: the Corollary and its proof.
