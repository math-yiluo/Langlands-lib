# Generic nonvanishing of `Hom(r^G_J i^G_I (ʷ⁻¹τ_s), τ_s)` in an unramified family

Module `Langlands.Covering.KazhdanPatterson.KPOppositeGenericCore`.

## Main result

**`kpOppositeLevi_genericHom`.** Let `σ` be a central two-cocycle on `GL_r(F)` with values in
`μ_n(F)`, `n ≠ 0` in `F`, and `D` a local splitting. Let `I, J` be root subsets with
`kpRootShape r I = (kpRootShape r J).reverse`, and let `w` lift the block-reversal matrix of
`B = kpRootShape r J`; `hc` records that `x ↦ w x w⁻¹` maps `M̃_I` onto `M̃_J`. Let `τ` be an
irreducible smooth representation of `M̃_J` and `a : Fin k → ℤ` injective block exponents. For
`s ∈ ℝ` put `τ_s = τ ⊗ χ_s`, where `χ_s(m) = ∏ᵢ |det mᵢ|^{s aᵢ}`
(`coveredLeviBlockRealPowerCharacter`), and
```
K_s = r^G_J (i^G_I (ʷ⁻¹τ_s))      (kpLeviJacquet, kpLeviInduction, conjugationFunctor).
```
Then for all but finitely many `s` there is an intertwiner `K_s → τ_s` that is nonzero on some
vector.

This is the generic Hom computation of Bernstein–Deligne–Kazhdan, *Trace Paley–Wiener theorem
for reductive p-adic groups* (1986), proof of Lemma 5.4(iii), carried out here for covers of
`GL_r`. Kaplan–Lapid–Zou, *Classification of irreducible representations of metaplectic covers
of the general linear group over a non-archimedean local field* (Represent. Theory 27, 2023),
proof of Proposition 5.2(5), invoke that lemma for covers of `GL_r`.

## Proof

1. **The central element.** Let `ϖ` be a uniformizer and `z` the `n`-th power of a lift of the
   block scalar matrix `diag(ϖ^{a₁} I, …, ϖ^{a_k} I)`. Then `z` is central in `M̃_J`
   (`pow_mem_center_of_coveredLeviBlockProjection_mem_center`). Its image is diagonal with
   entries `ϖ^{n a(i(k))}`, and it lies in the covered torus `M̃_∅`. Since `τ` is irreducible,
   `z` acts on `τ` by `ω(z)` (Renard III.1.10, `Renard.Smooth.centralCharacter`). Hence `z` acts
   on `τ_s` by `c_s = χ_s(z) ω(z)`.
2. **Annihilating polynomials, independent of `s`.** For every pair `d = (I', π)` of a root
   subset and a permutation, let `g_π = kpPermutationLift σ π` and `y_π = g_π⁻¹ z g_π ∈ M̃_∅`
   (`mem_kpStandardLevi_empty_of_conj`). When `I' ⊆ I` and `y_π` commutes with `M̃_{I'}`,
   `kpLeviJacquet_exists_monic_aeval_eq_zero` gives a monic `P_d` killing `y_π` on
   `r^I_{I'} (ʷ⁻¹τ)`; otherwise `P_d = 1`.
3. **The geometric lemma.** `kpLeviGeometricLemma` filters `K_s`. Its pieces are indexed by the
   minimal representatives `π` of `W_J \ W / W_I`. The piece of `π` is
   `i^J_{J_π}(ᵍ(r^I_{I_π}(ʷ⁻¹τ_s)))` for a lift `g` of `π`.
4. **The open piece.** The block reversal `w_B` is such a representative
   (`reversePermutation_isMinimalRepresentative_reverse`); let `j₀` be its index. For it `g` and
   `w` have the same image, so `w g⁻¹` lies in the kernel of the projection, which is central.
   Hence `I_π = I`, `J_π = J`, and the piece is isomorphic to `τ_s`
   (`kpOppositeOpenPiece_nonempty_iso`, using `kpLeviJacquetSelfIso`, `kpLeviInductionSelfIso`
   and `eq_of_kpLevi_eq`). In particular `z` acts on it by `c_s`, and it is nonzero.
5. **The other pieces.** For `j ≠ j₀`, with `π = (e j)`, the element `g⁻¹ z g` equals `y_π`
   (the kernel is central). It commutes with `M̃_{I_π}` and lies in `M̃_{I_π}`. `ʷ⁻¹τ_s` is the
   twist of `ʷ⁻¹τ` by `ψ_s = χ_s ∘ Ad(w)`. This character has positive real values and open
   kernel, so it is trivial on every compact subgroup (`units_eq_one_of_mem_compactSubgroup`),
   hence on the unipotent elements (`kpLevi_character_eq_one_of_mem_unipotent`, using
   `kpStandardUnipotent_isLimitOfCompactSubgroups`). By `kpLeviJacquet_twist_aeval_eq_zero`,
   `P_d(ψ_s(y_π)⁻¹ X)` kills `y_π` on `r^I_{I_π}(ʷ⁻¹τ_s)`. By `kpLeviInduction_aeval_eq_zero` it
   then kills `z` on the piece `j`.
6. **Values at `c_s`.** The image of `w y_π w⁻¹` is diagonal with entries permuted by
   `(w_B π⁻¹)⁻¹` (`projection_reversal_conj_entry`). By
   `coe_coveredLeviBlockRealPowerCharacter_of_zpow_diagonal` and `rpow_ratio_eq`,
   ```
   ψ_s(y_π)⁻¹ c_s = ω(z) · |ϖ|^{s M_π},   M_π = n (∑ₖ a_{i(k)}² − ∑ₖ a_{i(k)} a_{i(θ⁻¹ k)}),
   ```
   with `θ = w_B π⁻¹`. For `π ≠ w_B` the permutation `θ` does not preserve the blocks
   (`eq_reversePermutation_of_mul_inv_mem_blockWeyl`), so `M_π ≠ 0`
   (`blockExponent_sum_sub_ne_zero`, from `sum_mul_perm_lt_sum_sq`).
7. **The finite exceptional set.** The set
   `S = ⋃_d {s | M_d ≠ 0 ∧ P_d(ω(z) |ϖ|^{s M_d}) = 0}` is finite. Indeed, each `P_d` is monic,
   so it has finitely many roots (`Polynomial.finite_setOfPred_isRoot`). And
   `s ↦ ω(z)|ϖ|^{s M_d}` is injective for `M_d ≠ 0`, since `0 < |ϖ| < 1`.
   For `s ∉ S` the hypotheses of `CentralEigenspaceSplitting.exists_gradedMap_ne_zero` hold
   with the scalar `c_s` and the polynomials of step 5. Composing its map with the isomorphism
   of the open piece onto `τ_s` gives the required intertwiner.

## Auxiliary results

- `units_eq_one_of_mem_compactSubgroup`: a positive-real-valued character with open kernel is
  trivial on compact subgroups. The kernel meets the subgroup in an open subgroup of finite index
  (`Subgroup.quotient_finite_of_isOpen`), so `χ(g)^m = 1` with `χ(g) > 0`.
- `kpLevi_character_eq_one_of_mem_unipotent`, `coveredLeviBlockRealPowerCharacter_pos`,
  `coe_coveredLeviBlockRealPowerCharacter_of_zpow_diagonal`, `kpOppositeOpenPiece_nonempty_iso`,
  `projection_reversal_conj_entry`, `blockExponent_sum_sub_ne_zero`, as above.
- `Langlands.SmoothRep.hom_injective_of_iso`, `Langlands.SmoothRep.hom_inv_apply_of_iso`: the
  underlying maps of an isomorphism of smooth representations are injective and mutually inverse.
- `rpow_ratio_eq`: `(u^{sY})⁻¹ (u^{sX} w) = w u^{s(X−Y)}` for `u > 0`.
