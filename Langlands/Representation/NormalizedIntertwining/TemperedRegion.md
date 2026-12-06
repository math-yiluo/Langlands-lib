# Each point of the strict tempered range lies in a tempered decay region

This module, in the namespace `Langlands.NormalizedIntertwining.TemperedStrict`, shows that every
parameter `s` of the strict positive chamber lies in one of the tempered decay regions of
`Langlands.Representation.NormalizedIntertwining.TemperedDecay`, with `t` depending on `s`:

```text
theorem exists_mem_temperedRegion (s : Fin B.length → ℂ)
    (hs : ∀ kl ∈ permutationInversions B.length σ, 0 < (s kl.1 - s kl.2).re) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧
      parameterMap F B (parameterPoint F.canonicalTopologicalData s) ∈
        temperedRegion F t B σ (slackUnit F t)
```

Here `B` is a block shape of `N = m + 1`, `σ` a permutation of the blocks,
`parameterMap F B (parameterPoint … s)` the unramified character `χ_s` of the block Levi subgroup
attached to `s` (from `Langlands.Representation.NormalizedIntertwining.UnnormalizedRegion`), and
`slackUnit F t = q^t`, `q` the residue cardinality. So whenever `Re(s_k - s_l) > 0` on the
inversions of `σ`, the local decay estimate `isLocallyUniformQuotientDecayOn_tempered` applies at
`χ_s` with `ε = t` and slack `q^t > 1` (`one_lt_slackUnit`), and its spherical majorant is
integrable.

## Contents

**Block sizes.** `sizeBefore B b` and `sizeAfter B b` count the coordinates in the blocks before
and after block `b`; `sizeBefore_add_add_sizeAfter` (`before + n_b + after = m + 1`) and
`index_val_eq_sizeBefore_add` (the coordinate in position `j` of block `b` is `before + j`), with
the finite-sum helpers `sum_castLE_eq_sum_filter` and `sum_filter_lt_add_add_sum_filter_gt`.

**Modulus at diagonal uniformizers.** Let `ϖ_a` be the diagonal matrix with the uniformizer in
place `a` and `1` elsewhere, and `b = blockIndex B a`.

- `closedRestrictCharacter_torusLevi_mulSingle`: `δ_P(ϖ_a) = |ϖ|^{after - before}`. The Library's
  explicit block modulus (`B.generalLeviModulus_eq`, `leviModulus_apply`) is a product over pairs of
  blocks of ratios of powers of block determinant norms; only block `b` has nontrivial determinant
  (`blockDeterminants_torusLevi_mulSingle`), and `prod_modulus_ite` evaluates that product.
- `norm_closedHalfCharacter`: `|δ_P^{1/2}(x)| = sqrt(δ_P(x))`.
- `normalizedAbsUnits_uniformizerUnit_val`: `|ϖ| = q⁻¹`.

**The tempered weight of `χ_s`.** `temperedUnif_parameter_val`:

```text
temperedUnif F ε B χ_s a = q ^ (a - m/2 + ε c_a - Re s_{b(a)})
```

with `c_a = blockExponent B a = n_b - 1 - 2j`. Indeed `|δ_P^{1/2}|(ϖ_a) = q^{-(after - before)/2}`,
`|χ_s(ϖ_a)| = q^{-Re s_b}` (`norm_parameterMap_torusLevi`) and the block weight is
`q^{-(1/2 - ε) c_a}`; the exponents add up to `a - m/2 + ε c_a - Re s_b` because
`a = before + j` and `before + n_b + after = m + 1`.

**Root values.** `rootValue_temperedBeta` telescopes the root value of the comparison character
`sphericalChar (temperedBeta F ε B c χ)` at a pair `i < j`: it is
`ψ_i / ψ_j · c^{j - i} · q^{j - i}` with `ψ = temperedUnif F ε B χ` (from
`rootValue_sphericalChar` and `prod_increment_Ioc`). For `χ = χ_s`, `ε = t` and `c = q^t` this is
`q^{t K_{ij} - R_{ij}}` with `K_{ij} = c_i - c_j + (j - i)` and
`R_{ij} = Re(s_{b(i)} - s_{b(j)})`.

## The region

`parameterMap_mem_temperedRegion_of_lt`: the root condition asks that the root value be `< 1`,
i.e. `t K_{ij} < R_{ij}`, for every pair of coordinates `i < j` inverted by
`τ = B.blockPermutation σ⁻¹`; so `χ_s ∈ temperedRegion F t B σ (q^t)` as soon as these
inequalities hold. Such a pair lies in different blocks with `(b(i), b(j))` an inversion of `σ`
(`mem_permutationInversions_blockIndex`).

- `exists_mem_temperedRegion`: under `hs`, every `R_{ij}` above is `> 0`. Each of the finitely
  many conditions `t K_{ij} < R_{ij}` holds for all `t` near `0`, as does `t < 1/2`;
  intersecting these neighbourhoods of `0` with `(0, ∞)` gives the required `t`.
- `exists_forall_mem_temperedRegion t`: for fixed `t` there is `c` (namely
  `∑_{i,j} |t K_{ij}|`) such that `χ_s ∈ temperedRegion F t B σ (q^t)` whenever
  `Re(s_k - s_l) > c` for every inversion `(k, l)` of `σ`.

## Relation to the literature

In Waldspurger, *La formule de Plancherel pour les groupes `p`-adiques*, Proposition IV.2.1, the
intertwining integral of an induced tempered representation converges on the open chamber
`Re(s_k - s_l) > 0` for the inversions of `σ`. In this formalization that convergence comes from
the decay regions of `TemperedDecay`, which depend on an auxiliary `ε`; this module shows that
the chamber is covered by them, with `ε` depending on `s`.

## Dependencies

Imports: `Langlands.Representation.NormalizedIntertwining.TemperedDecay` (`temperedUnif`,
`blockWeight`, `blockExponent`, `temperedBeta`, `temperedRegion`) and
`Langlands.Representation.NormalizedIntertwining.UnnormalizedRegion`
(`norm_parameterMap_torusLevi`, `mem_permutationInversions_blockIndex`,
`blockDeterminants_torusLevi_mulSingle`; through its imports also `parameterMap` from
`UnnormalizedParameters` and `rootValue_sphericalChar`, `prod_increment_Ioc` from
`UnnormalizedMinorBound`).
