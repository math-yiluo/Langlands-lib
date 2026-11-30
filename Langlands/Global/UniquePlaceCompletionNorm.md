# Norms on the completion at a place with one place above it

Module `Langlands.Global.UniquePlaceCompletionNorm`, namespace `Langlands.Global`.

## Continuous automorphisms of a discretely normed field are isometries

Let `K` be a normed field whose nonzero norms are integer powers of some `q > 1`, and suppose some
element has norm `q⁻¹`.

- `norm_map_lt_one_of_continuous`, `norm_map_lt_one_iff_of_continuous`: if a ring automorphism `θ`
  and its inverse are continuous, then `‖θ x‖ < 1` exactly when `‖x‖ < 1`. This is because
  `‖x‖ < 1` holds exactly when `x^k → 0`.
- `norm_map_lt_norm_map_iff_of_continuous`: hence `θ` preserves the strict order of norms. Apply the
  previous point to `x / y`.
- `norm_le_inv_of_norm_lt_one`: by discreteness, a nonzero element of norm `< 1` has norm at most
  `q⁻¹`.
- `norm_map_eq_of_continuous`: `θ` preserves the norm. First `‖θ ϖ‖ = ‖ϖ‖ = q⁻¹` for the element
  `ϖ` of norm `q⁻¹`, using both inequalities and the order preservation. Then an element of norm
  `q^k` is compared with `ϖ^{-k}`, which has the same norm, and order preservation applies in both
  directions.

## Finite completions of number fields

For a finite place `w` of a number field:

- `one_lt_absNorm_real`: `1 < N(w)`;
- `finiteCompletion_norm_eq_zpow`: `‖x‖ = N(w)^{-ord x}` for `x ≠ 0`, with
  `ord = (CompletionPadic.topologicalData w).ord`. This is the Library's
  `HeckeDivisor.local_norm_eq`.
- `isCompact_norm_eq_one_units`: the norm-one units form a compact set. They are a closed subset of
  the compact ring of integers (`isCompact_adicCompletionIntegers`), and `Units.val` is an open
  embedding.

## Norm invariance of `id ⊗ σ`

`norm_tensorUniqueCompletion_congr`: let `v` be a finite place of `F` with exactly one place `w` of
`E` above it, and let `h = tensorUniqueCompletion v w hw : F_v ⊗_F E ≅ E_w`. Then
`‖h ((id ⊗ σ) a)‖ = ‖h a‖` for every `σ ∈ Aut(E/F)`. The proof applies `norm_map_eq_of_continuous`
to `θ = h ∘ (id ⊗ σ) ∘ h⁻¹`:

- `h` and `h⁻¹` are continuous (`tensorUniqueCompletion_bicontinuous`);
- `id ⊗ σ` and its inverse are `F_v`-linear, hence continuous for the module topology;
- the norms of `E_w` are discrete with a uniformizer of norm `N(w)⁻¹`
  (`HeckeEulerProduct.norm_uniformizerUnit`).

## Provenance

These are internal lemmas. The first part is the standard fact that a continuous automorphism of a
discretely valued field preserves its normalized absolute value. The last part is the invariance of
the normalized absolute value of `E_w` under the decomposition group, read through
`F_v ⊗_F E ≅ E_w`.
