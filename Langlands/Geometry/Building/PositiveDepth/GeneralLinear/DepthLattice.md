# Depth lattices of matrices and their congruence groups

Module `Langlands.Geometry.Building.PositiveDepth.GeneralLinear.DepthLattice`, namespace
`Langlands.Geometry.Building.GeneralLinearPositiveDepth`.

Let `F` be a nonarchimedean local field with normalized order `ord = Langlands.FML.ord F`
(an additive valuation with values in `ℤ ∪ {∞}`), residue field `𝓀[F]` with `q` elements,
`N` a natural number and `y : Fin N → ℝ` real weights. Write `c_{kl} = y_k - y_l`.

These are the Moy–Prasad lattices and groups of `GL_N` at a point of the standard apartment
whose root values are `c_{kl}` (Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, 2023,
`kaletha-prasad-2023-bruhat-tits-new-approach`, §15.1 for `GL_N`; Moy–Prasad filtration as in
§13.2). The module treats them as pure matrix algebra; their identification with the groups
`P_{x,r}` of parahoric-building data is in
[`DiagonalDepth`](DiagonalDepth.md).

## Definitions

- `depthExponent y r k l = ⌈r - (y_k - y_l)⌉`.
- `depthLattice F y r : AddSubgroup (Matrix (Fin N) (Fin N) F)`, the depth lattice `L_r`: the
  matrices `X` with `ord X_{kl} ≥ ⌈r - c_{kl}⌉` for all `k, l` (`mem_depthLattice`).
- `depthGroup y hr : Subgroup (GL (Fin N) F)` for `hr : 0 < r`, the group
  `M_r = {g | g - 1 ∈ L_r}` (`mem_depthGroup`).
- `depthGroupEquiv y hr : M_r ≃ L_r`, `g ↦ g - 1`.
- `coordLattice F n : AddSubgroup F`, the elements of order at least `n`
  (`(Langlands.FML.lattice F n).toAddSubgroup`, `mem_coordLattice`).

## Results

- `depthLattice_antitone`: `L_s ⊆ L_r` for `r ≤ s`.
- `mul_mem_depthLattice`: `L_r L_s ⊆ L_{r+s}`, since `c_{kl} = c_{km} + c_{ml}` and
  `⌈a + b⌉ ≤ ⌈a⌉ + ⌈b⌉`.
- `one_mem_depthLattice_zero`: `1 ∈ L_0`.
- `le_ord_of_add_mulVec_eq`: **the key estimate.** If `X ∈ L_r` with `r > 0` and `u + X u = w`
  for vectors `u, w`, then every bound `ord w_k ≥ ⌈t - y_k⌉ (all k)` holds for `u` as well.
  Otherwise choose `k₀` with `u_{k₀} ≠ 0` minimizing `ord u_k + y_k`; this minimum is `< t`, and
  every term of `u_{k₀} = w_{k₀} - Σ_l X_{k₀ l} u_l` has order `> ord u_{k₀}`, a contradiction.
- `det_one_add_ne_zero`: for `X ∈ L_r`, `r > 0`, `1 + X` is invertible (a vector `v` with
  `v + X v = 0` satisfies every bound, so `v = 0`; `Matrix.exists_mulVec_eq_zero_iff`).
- `inv_mem_depthLattice_zero`: if `g - 1 ∈ L_r`, `r > 0`, then `g⁻¹ ∈ L_0` (the estimate applied
  to the columns of `g⁻¹`, with `w` the columns of `1`).
- `depthGroup`: `M_r` is a subgroup, since `gh - 1 = (g-1)(h-1) + (g-1) + (h-1)` and
  `g⁻¹ - 1 = -g⁻¹(g - 1)`; `depthGroup_antitone`, `mem_depthLattice_zero_of_mem_depthGroup`.
- `card_depthGroup_quotient`: **cosets.** For `0 < r ≤ s`, `|M_r / M_s| = |L_r / L_s|`:
  `depthGroupEquiv` is a bijection (surjective by `det_one_add_ne_zero`), and for
  `a, b ∈ M_r`, `a⁻¹ b ∈ M_s` exactly when `b - a ∈ L_s`, because `b - a = a (a⁻¹b - 1)` and
  `a⁻¹b - 1 = a⁻¹(b - a)` with `a, a⁻¹ ∈ L_0` (`Quotient.congr`).
- `relIndex_coordLattice_succ`: `[{ord ≥ m} : {ord ≥ m + 1}] = q`, from the surjection
  `t ↦ residue(π t)` onto `𝓀[F]`, `ord π = -m` (`Langlands.FML.ord_surjective_nonzero`), whose
  kernel is `{ord ≥ m + 1}` (`Langlands.FML.mem_maximalIdeal_iff_ord_pos`).
- `relIndex_coordLattice_add`, `card_coordLattice_quotient`: `|{ord ≥ a} / {ord ≥ b}| = q^(b-a)`
  for `a ≤ b`, by induction (`AddSubgroup.relIndex_mul_relIndex`).
- `card_depthLattice_quotient`: **the order of `L_r / L_s`.** For `r ≤ s`,
  `|L_r / L_s| = q ^ Σ_{k,l} (⌈s - c_{kl}⌉ - ⌈r - c_{kl}⌉)`, from the surjection of `L_r` onto
  `Π_{k,l} {ord ≥ ⌈r - c_{kl}⌉} / {ord ≥ ⌈s - c_{kl}⌉}` with kernel `L_s ∩ L_r`
  (`QuotientAddGroup.quotientKerEquivOfSurjective`, `Nat.card_pi`).
