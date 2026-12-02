# Constant terms of partial Eisenstein series over Bruhat cells

Module `Langlands.Global.EisensteinConstantTerm.CellSeries`. It restricts the unfolding
computation of `Langlands.Global.EisensteinConstantTerm.Core` to a union of Bruhat cells. Let
`w_i` (`i ∈ I`) be representatives of `Q(F) \ G(F) / P(F)` and let `S ⊆ I`. The partial series
sums `Φ(γ x)` over the cosets `P(F) γ` inside the double cosets `P(F) w_i⁻¹ Q(F)` with `i ∈ S`.
Its constant term along a normal subgroup `V` of `Q` is the part of the Bruhat expansion of
the full series that belongs to the indices in `S`.

## Group lemmas (`section Group`)

These hold for subgroups `Gr`, `P`, `Q`, `V` of a group `H` with `BruhatData Gr P Q V w`
(module `Langlands.Global.EisensteinConstantTerm.Bruhat`).

- In `tsum_out_eq_tsum_bruhatPoint`, let `g` be left `P`-invariant on `Gr`. Then the sum of `g`
  over the chosen representatives of `P \ Gr` equals the sum of `g` over the Bruhat points
  `w_i⁻¹ ν γ` of `BruhatIndex`. The proof reindexes along `bruhatEquiv`, as
  `tsum_out_eq_tsum_bruhat` does for functions left `P`-invariant on all of `H`.
- In `mem_cells_mul_iff`, let `D` contain a point `x w_i y` (`x ∈ Q`, `y ∈ P`) exactly when
  `i ∈ S`, and let every point of `Gr` lie in some `Q w_i P`. Then membership of `z ∈ Gr` in
  `D` is unchanged by `z ↦ δ z π` for `δ ∈ Q`, `π ∈ P`.
- In `bruhatPoint_inv_mem_iff`, the inverse `γ⁻¹ ν⁻¹ w_i` of the Bruhat point of an index with
  first component `i` lies in such a `D` exactly when `i ∈ S`.
- In `tsum_out_indicator_mul_left`, let `g` be left `P`-invariant, and let `D` be invariant on
  `Gr` under `z ↦ δ⁻¹ z π` (`π ∈ P`). Then the sum over `P \ Gr` of `g(z x)`, restricted to the
  representatives `z` with `z⁻¹ ∈ D`, does not change when `x` is replaced by `δ x`. The proof
  reindexes along the right action `ambientRight` of `δ`, as `tsum_out_mul_left` does for the
  unrestricted sum.

## The partial series (`section Main`)

`cellSeries p D Φ x` is `∑'_{c ∈ P(F) \ G(F)} 1_{D⁻¹}(γ_c) Φ(γ_c x)`, where `γ_c` is the chosen
representative of `c` (`Quotient.out`). For `D = Q(F) w P(F)` the cosets with `γ_c⁻¹ ∈ D` are
those inside `P(F) w⁻¹ Q(F)`.

### `constantTerm_cellSeries_eq_of_measurable`

As in `constantTerm_series_eq_of_measurable` (module
`Langlands.Global.EisensteinConstantTerm.Core`), the hypotheses give representatives `w` of
`Q(F) \ G(F) / P(F)`,
the subgroups `Q'_i`, `V` normal in `Q` with `V(F) \ V(𝔸)` compact, a measurable left
`P(F)`-invariant `Φ`, the bound `B₀` on `∑'_c ‖Φ(γ_c v g)‖ₑ` for `v ∈ V(𝔸)`, and the
identification `hB` of `R i y` with the unfolded integral. In addition there are a set
`D ⊆ G(𝔸)` and a finite set `S` of indices such that `x w_i y ∈ D ↔ i ∈ S` for all `x ∈ Q(F)`
and `y ∈ P(F)`.

The theorem gives the following conclusions.

1. `Int i (γ_c g)` holds for every `i` and every `c ∈ Q'_i \ Q(F)`.
2. `c ↦ R i (γ_c g)` is summable for every `i`.
3. `subgroupConstantTerm F (iV ≫ q) (cellSeries p D Φ) g = ∑_{i ∈ S} ∑'_c R i (γ_c g)`.

The proof uses the unfolding of `constantTerm_series_eq_of_measurable` for the cells in `S`.

- Reindexing the full series of absolute values by `j = (i, c)` with `tsum_out_eq_tsum_bruhat`
  gives `∑'_j L_j ≤ B₀` pointwise. Over the fundamental domain `s` of `V(F)`, this gives
  `∑'_j ∫⁻_s L_j < ∞`. The unfolding lemma `unfold_conj_of_measurable` and `hB` then give
  `Int i (γ_c g)` and identify `R i (γ_c g)` with `∫_s G_j dμ_V`, whose norm is bounded by
  `∫⁻_s L_j`. These bounds give the first two conclusions for all cells.
- The partial series is measurable along `V(𝔸) g`. It is left invariant under `V(F) ⊆ Q(F)`:
  apply `tsum_out_indicator_mul_left`, whose invariance hypothesis on `D` is
  `mem_cells_mul_iff`. So its constant term is `∫_s cellSeries p D Φ (v g) dμ_V`
  (`integral_out_eq`).
- Pointwise, `tsum_out_eq_tsum_bruhatPoint` and `bruhatPoint_inv_mem_iff` rewrite the partial
  series at `v g` as the sum over the Bruhat index of `Φ(w_i⁻¹ ν γ_c v g)` when `i ∈ S`, and `0`
  otherwise. The function `z ↦ 1_{D⁻¹}(z) Φ(z y)` is left `P(F)`-invariant on `G(F)` because
  of `mem_cells_mul_iff`. Summability of the full series gives
  `cellSeries p D Φ (v g) = ∑'_j G'_j(v)`, where `G'_j = G_j` if `i ∈ S` and `G'_j = 0`
  otherwise.
- `∑'_j ∫⁻_s L_j` bounds the sum of the integrals of the norms, so `integral_tsum` exchanges the
  integral with the sum over `j`. Then `∫_s G'_j = R i (γ_c g)` for `i ∈ S` and `0` otherwise. Splitting the
  sum over `j` with `Summable.tsum_sigma` and `tsum_fintype` leaves `∑_{i ∈ S} ∑'_c R i (γ_c g)`.

### Invariance and continuity

- `cellSeries_mul_left` shows `cellSeries p D Φ` is left invariant under `Q(F)` for `D` as above
  and any set of indices `S` (`tsum_out_indicator_mul_left` and
  `mem_cells_mul_iff`).
- `continuous_cellSeries` assumes `Φ` is continuous and the terms `Φ(γ_c g)` are bounded by a
  summable sequence on every compact set. Then `cellSeries p D Φ` is continuous for every
  `D`. Each term is `Φ(γ_c ·)` or `0`, and `continuousOn_tsum` applies on a compact
  neighbourhood of each point.

## Provenance

The computation is that of Bernstein–Lapid Lemma 6.10 and (6.17) (J. Bernstein and E. Lapid,
*On the meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024),
registered as `bernstein-lapid-2024-meromorphic-continuation-eisenstein`, journal p. 208) and
of Mœglin–Waldspurger II.1.7 (*Spectral decomposition and Eisenstein series*, 1995, registered
as `moeglin-waldspurger-1995-spectral-decomposition`, printed pp. 91–93). There the series over
`P(F) \ G(F)` is split into the double cosets `Q(F) w P(F)`, and each part is unfolded
separately. This gives the formula for any union of the parts. Lapid
(2011, §6, p.322) states the constant term of one Bruhat summand along a smaller parabolic
and the module
`Langlands.Global.AdelicBruhatSummandConstantTermFibreProof` proves it with the partial series
of one double coset. Packaging a part as the partial series `cellSeries` is internal to the
Library.
