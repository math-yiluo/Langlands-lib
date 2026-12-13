# Inserting a factor into a finite tensor product of irreducible representations

`Langlands/Representation/FiniteTensorSlotInsertion.lean` complements
`Langlands/Representation/FiniteTensorIsotypy.lean` (whose notation it uses:
`slotRep`, `jointIntertwiners`, `jointEval`, `Commuting`). It contains purely
algebraic facts about joint intertwiners from a finite tensor product of
irreducible representations, a factorization lemma for bilinear forms with
values in a line of functionals, and the bookkeeping for adding one index `w`
to a finite index set `S`. They are the linear algebra behind enlarging the finite
set of places `S` one place at a time in the semilocal Whittaker argument of
Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2,
p. 126, where the space of `⨂_{v∈S} V_v`-isotypic vectors is written as
`V_S ⊗ V^S`.

Everything is over an arbitrary field `k`; irreducibility and Schur's lemma are
explicit hypotheses (`[∀ i, (ρ i).IsIrreducible]` and
`hS : ∀ i φ, ∃ c, φ = c • id`).

## Fixed vectors and bilinear forms into a line (section `Fixed`)

- `fixedVectors Φ`, for a set `Φ` of linear maps `F → F`: the subspace of
  vectors `f` with `φ f = f` for every `φ ∈ Φ` (`mem_fixedVectors`).
- `exists_eq_mul_of_flip_mem hWh B hB`: if `Wh` is a subspace of rank one of
  the dual of `V` and `B : V → Y → k` is bilinear with `u ↦ B u y` in `Wh` for
  every `y`, then `B u y = ℓ u * L y` for linear forms `ℓ` on `V` and `L` on
  `Y`. Proof: `Wh` is spanned by one nonzero `l₀`; pick `u₀` with
  `l₀ u₀ ≠ 0` and take `ℓ = (l₀ u₀)⁻¹ • l₀`, `L = B u₀`.

## Joint intertwiners (section `Descent`)

Setting: monoids `G i`, representations `ρ i` on `V i` and `π i` on `F`, a
subspace `W ≤ F`.

- `jointIntertwiners_mono`: `W ≤ W'` implies
  `jointIntertwiners ρ π W ≤ jointIntertwiners ρ π W'`.
- `compIntertwiners φ hW hπ`: for a linear map `φ : F → F` that preserves `W`
  and commutes with every `π i g`, composition `T ↦ φ ∘ T` as a linear
  endomorphism of `jointIntertwiners ρ π W` (`compIntertwiners_apply`).
  `jointEval_lTensor_compIntertwiners`: evaluating after applying it on the
  second tensor factor is applying `φ` after evaluating.
- `eq_zero_of_apply_eq_zero [Fintype ι] hπ hS hT hy hTy`: a joint intertwiner
  `T` with `T y = 0` for one vector `y ≠ 0` of `⨂ᵢ V i` is zero. Proof:
  `y ⊗ T` evaluates to `0`, so it is `0` by `jointEval_injective`, and a pure
  tensor `y ⊗ T` with `y ≠ 0` vanishes only when `T = 0`
  (`TensorMultiplicity.tmul_ne_zero`).
- `inf_fixedVectors_le_range_jointEval [Fintype ι] hπ hS hΦW hΦπ hW`: if `W` is
  contained in the image of `jointEval ρ π W`, and every map of `Φ` preserves
  `W` and commutes with the actions `π i`, then the vectors of `W` fixed by
  `Φ` are in the image of `jointEval ρ π (W ⊓ fixedVectors Φ)`. Proof: write
  `f = jointEval z` and expand `z = Σ_j B j ⊗ c j` in a basis `B` of `⨂ᵢ V i`
  (`TensorProduct.equivFinsuppOfBasisLeft`). For `φ ∈ Φ`, applying
  `compIntertwiners φ` to the coefficients gives a tensor with the same
  evaluation `φ f = f`, hence (injectivity of `jointEval`) the same tensor, so
  each coefficient `c j` satisfies `φ ∘ c j = c j`. Thus every `c j` takes
  values in `W ⊓ fixedVectors Φ`, and `f` is the evaluation of
  `Σ_j B j ⊗ c j` there.

## Adding an index (section `Insertion`)

Setting: `α` with decidable equality, a finset `S`, a point `w`, spaces `V j`
indexed by `j ∈ insert w S`.

- `insertIncl w i : ↥(insert w S)` for `i ∈ S`, and `insertNew S w`, the point
  `w` of `insert w S`.
- `extendFamily x u`: the family on `insert w S` equal to `x` on `S` and to `u`
  at the remaining point (`extendFamily_of_mem`, `extendFamily_of_not_mem`,
  `extendFamily_incl`; `extendFamily_new` when `w ∉ S`; `extendFamily_eq`:
  every family is the extension of its restriction to `S` and its value at
  `w`). `extendFamily_update`, `update_extendFamily_new`: compatibility with
  changing one coordinate. Auxiliary: `familyAt`, `familyNew`,
  `eq_of_not_mem`.
- `insertTensor u : (⨂_{i ∈ S} V i) →ₗ[k] ⨂_{j ∈ insert w S} V j`, the linear
  map `y ↦ y ⊗ u` (lift of the multilinear map `insertMultilinear u`), with
  `insertTensor_tprod` and `tprod_eq_insertTensor` (every pure tensor on
  `insert w S` is `insertTensor` of its value at `w` applied to the pure
  tensor of its restriction to `S`).
- `insertTensor_add`, `insertTensor_smul` (for `w ∉ S`): `insertTensor u y` is
  linear in `u` (by `PiTensorProduct.induction_on` in `y` and multilinearity
  of the pure tensor in the coordinate `w`, via `update_extendFamily_new`).
  `insertBilinear hw` bundles `(u, y) ↦ y ⊗ u` as a bilinear map
  (`insertBilinear_apply`).
- `insertTensor_slotRep`: `insertTensor u` intertwines the action of `G i` on
  the factor `i ∈ S` on both sides.
- `slotRep_new_insertTensor hw`: for `w ∉ S`, acting by `g ∈ G w` on the factor
  `w` of `y ⊗ u` gives `y ⊗ ρ_w(g) u`.

## Main theorem

`mem_span_comp_insertTensor ρ π W hπ hS hW hT`: let `W` be contained in the
image of `jointEval ρ π W` for the factors indexed by `insert w S`, assume the
actions `π i`, `i ∈ S`, pairwise commute and the `ρ i`, `i ∈ S`, are
irreducible with scalar self-intertwiners. Then every joint intertwiner
`T : ⨂_{i ∈ S} V i → W` for the factors indexed by `S` lies in the span of the
maps `y ↦ m (y ⊗ u)` with `m ∈ jointIntertwiners ρ π W` (factors indexed by
`insert w S`) and `u ∈ V w`.

No hypothesis on the factor at `w` is needed beyond the hypothesis `hW`.

**Proof.** The maps `m ∘ insertTensor u` are joint intertwiners for `S`
(`insertTensor_slotRep`); let `N` be the subspace of
`jointIntertwiners` (for `S`) they span. If `⨂_{i ∈ S} V i = 0`, then `T = 0`.
Otherwise take `y₀ ≠ 0`. Every vector of `W` is in the image of the evaluation
map for `S` restricted to `(⨂_{i ∈ S} V i) ⊗ N`: by `hW` it is a sum of values
`m (⨂ z)` with `z` a family on `insert w S`, and
`m (⨂ z) = (m ∘ insertTensor (z w)) (⨂_{i ∈ S} z i)` (`tprod_eq_insertTensor`).
Apply this to `T y₀ ∈ W`: there is `z'` in `(⨂_{i ∈ S} V i) ⊗ N` whose image in
`(⨂_{i ∈ S} V i) ⊗ jointIntertwiners` has the same evaluation as `y₀ ⊗ T`,
hence equals `y₀ ⊗ T` by `jointEval_injective`. Mapping by the quotient
`jointIntertwiners → jointIntertwiners / N` kills the image of
`(⨂_{i ∈ S} V i) ⊗ N`, so `y₀ ⊗ [T] = 0`; since `y₀ ≠ 0`,
`TensorMultiplicity.tmul_ne_zero` gives `[T] = 0`, that is, `T ∈ N`.
