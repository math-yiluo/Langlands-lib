# Finiteness of cuspidal-pair sections at the infinite places

Module `Langlands.Global.Factors.CuspidalPairEisensteinJointSectionFinite`.

## Purpose

Let `φ` be a section of the cuspidal-pair Eisenstein series (`IsSection T T' φ`) on
`GL_N(𝔸)`, `N = r + t + 2`, with block shape `blockShape r t`. Write `ι_∞ = jointInclusion N`
for the map placing a family `(g_i)` of components at all infinite places `i` into `GL_N(𝔸)`
with identity finite component, and `unitaryCompact (placeField i) N` for the unitary group at
the place `i` (orthogonal at a real place).

This module proves two finiteness properties of `φ` at the infinite places:

1. **Expansion under the joint unitary group.** The right translates of `φ` by
   `ι_∞(κ)`, with `κ` unitary at every infinite place, span a finite-dimensional space. The
   module expands every such translate in finitely many of them, with coefficient functions
   on `∏_i GL_N(F_i)` that are smooth at each place and right finite under the joint unitary
   group.
2. **Finite archimedean support of the represented slices.** The tensors representing the
   twisted Levi slices of `φ` at the points of the standard maximal compact subgroup
   (`RepresentsSlice`, module `CuspidalPairEisensteinPadicSemilocalSlice`), taken to joint
   coefficients by `pairDecomposition` (module `CuspidalPairEisensteinJointBridge`), have their
   archimedean components in finite-dimensional subspaces `V_i` of the Levi coefficients that
   are stable under the compact Levi subgroups. Their finite translates, and the tensors
   representing the slices at `x ι_∞(κ)` for `x` trivial at the infinite places and `κ`
   unitary, have the same support.

Both come from the K-finiteness of the sections of the induced representation,
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §II.1,
pp. 643–644: the right translates of `φ` by the standard maximal compact subgroup span a
finite-dimensional space (the third component of `IsSection`). The statements are derived: the
paper uses these finiteness properties without writing them out. They are what is needed to
write the archimedean part of a section as a finite sum of joint transports of a joint
realization (module `JointCompactExpansion`), whose expansion theorem asks for joint
coefficients in `W ⊗ ⨂_i V_i` with `V_i` finite-dimensional and compact-stable.

## Expansion under the joint unitary group

- `finiteDimensional_jointUnitary_translates hφ`: the span of the functions
  `x ↦ φ (x ι_∞(κ))`, `κ` a family of unitary elements, is finite-dimensional.
  *Proof.* `ι_∞(κ)` lies in the standard maximal compact subgroup
  (`jointInclusion_mem_standardCompact`), so the span lies in the span of the right translates of
  `φ` by that subgroup, which is finite-dimensional by `IsSection`.
- `exists_jointUnitary_expansion hφ`: there are `d`, unitary families `κ a` and functions
  `c a : (∀ i, GL_N(F_i)) → ℂ` (`a : Fin d`) with
  `φ (x ι_∞(κ')) = ∑_a c a κ' · φ (x ι_∞(κ a))` for every unitary family `κ'` and every `x`;
  each `c a` is smooth in each place variable (`ContMDiff` of `y ↦ c a (update z i y)`), and the
  right translates `g ↦ c a (g k)` by unitary families `k` span a finite-dimensional space.
  *Proof.* Take a basis of the span `E` of the first item consisting of translates
  `x ↦ φ (x ι_∞(κ a))` (`exists_linearIndependent`). Each coordinate functional of the basis is
  a finite combination `∑_{y ∈ s_a} γ_a(y) · ev_y` of point evaluations
  (`ArchimedeanJacquet.exists_dual_eq_sum_eval`); set
  `c a g = ∑_{y ∈ s_a} γ_a(y) φ (y ι_∞(g))`, defined for all families `g`. Expanding the
  translate by `κ'` in the basis and evaluating at `x` gives the expansion. Smoothness: by
  `ι_∞(update z i g) = ι_∞(update z i 1) · ι_i(g)` (`jointInclusion_mulSingle`) each term is a
  smooth function of `g` (`smooth_left_offset`). Finiteness: the expansion applied at
  `y ι_∞(g)` gives `c a (g k) = ∑_{a'} c a' k · h_{a'}(g)` with
  `h_{a'}(g) = ∑_{y ∈ s_a} γ_a(y) φ (y ι_∞(g) ι_∞(κ a'))`, so the translates lie in the span of
  the finitely many `h_{a'}`.

## Finite archimedean support of the represented slices

- `finiteSliceEvaluation_of_representsSlice`: for `k` in the standard maximal compact subgroup and
  `z` representing the slice at `k`,
  `finiteSliceEvaluation C₀ C₁ z M = levFactor s M⁻¹ · (heightPower(ι(M)) · φ (ι(M) k))`, with
  `ι = leviEmbedding`. *Proof.* `heightPower_mul_compact`.
- `compactSliceMap s`, `compactSliceMap_apply`: the linear map sending a function `f` on
  `GL_N(𝔸)` to `M ↦ levFactor s M⁻¹ · heightPower(ι(M)) · f(ι(M))`.
- `finiteDimensional_compactSlices hφ C₀ C₁ s`: the tensors representing the slices of `φ` at
  the points of the standard maximal compact subgroup span a finite-dimensional space.
  *Proof.* `finiteSliceEvaluation` is injective (`finiteSliceEvaluation_injective`) and maps the
  span into the image under `compactSliceMap s` of the span of the right translates of `φ` by
  the compact subgroup.
- `exists_support_of_finiteDimensional Z P hZ`: for a finite-dimensional subspace `Z` and a
  linear map `P` into `W ⊗ ⨂_i LeviCoefficients (π i)`, there are finite-dimensional
  compact-stable `V_i` with `P z` in the range of `W ⊗ ⨂_i V_i` for all `z ∈ Z`. *Proof.* `P(Z)`
  is finitely generated; apply `exists_compactStable_support` to a finite generating set.
- `rTensor_mem_range_lTensor_of_monoid`: the range of `id ⊗ g` is stable under `f ⊗ id`, for
  additive commutative monoids (the same statement as `rTensor_mem_range_lTensor` of the module
  `CuspidalPairEisensteinJointBridge`, with monoid hypotheses, which unify directly with the
  instances on joint coefficients).
- `exists_compactSlice_support hφ A₀ A₁ s`: for finite slices `A₀`, `A₁` and block models `e₀`,
  `e₁` at all infinite places, there are finite-dimensional compact-stable `V_i` such that
  `pairDecomposition e₀ e₁ (sliceTensorLift A₀ A₁ z)` lies in the range of
  `PairFinite ⊗ ⨂_i V_i` for every `z` representing the slice at a point `k` of the standard
  maximal compact subgroup. *Proof.* `exists_support_of_finiteDimensional` applied to the linear
  map `pairDecomposition e₀ e₁ ∘ sliceTensorLift A₀ A₁` and to the finite-dimensional span given
  by `finiteDimensional_compactSlices`.
- `exists_compact_translate_of_representsSlice hφ hspan hx κ hκ hz`: assume `φ` is a section
  (`IsSection`) and `HasFiniteSliceSpan C₀ C₁ φ` (`hspan`), that is, at every point of the
  standard maximal compact subgroup the normalized Levi slice of `φ` lies in the product span of
  the two finite realizations `C₀`, `C₁`. If `x` is trivial at the infinite places, `κ` is
  unitary at every infinite place and `z` represents the slice at `x ι_∞(κ)`, then there are `k`
  in the standard maximal compact subgroup, a tensor `z₀` representing the slice at `k` and a
  finite Levi element `e` with `z = levFactor s (leviPair 1 e) • sliceTranslate C₀ C₁ e z₀`.
  *Proof.* Factor `x = p k` (`exists_parabolic_factor'`), make the parabolic factor finite
  (`exists_parabolic_factor_finite`, giving `q k'` with Levi part `leviPair 1 e`) and put
  `k = k' ι_∞(κ)`, which lies in the standard maximal compact subgroup. Applying
  `exists_representsSlice_compact` to `hspan` at this `k` supplies the tensor `z₀` representing
  the slice at `k`. Conclude with `representsSlice_parabolic` and uniqueness of representing
  tensors (`RepresentsSlice.unique`).
- `pairDecomposition_translate_mem_of_compact e₀ e₁ hV hk hz₀ e hz d₀ d₁`: assume the support
  condition `hV` of `exists_compactSlice_support` (for all `k` in the standard maximal compact
  subgroup and every `z` representing the slice at `k`, `pairDecomposition e₀ e₁
  (sliceTensorLift A₀ A₁ z)` lies in the range of `PairFinite ⊗ ⨂_i V_i`). Let `k` be in the
  standard maximal compact subgroup, `z₀` a tensor representing the slice at `k`, and `z` given as
  `z = levFactor s (leviPair 1 e) • sliceTranslate A₀ A₁ e z₀` for a finite Levi element `e`.
  Then for all finite elements `d₀`, `d₁` the joint coefficient of the finite translate
  `(finiteRepresentation d₀ ⊗ finiteRepresentation d₁) (sliceTensorLift A₀ A₁ z)` lies in the
  range of `PairFinite ⊗ ⨂_i V_i`. *Proof.* By `sliceTensorLift_sliceTranslate` and
  `pairDecomposition_finite`, the finite translates act on the first tensor factor only; the range
  is stable under such maps (`rTensor_mem_range_lTensor_of_monoid`) and under scalars.
- `pairDecomposition_translate_mem e₀ e₁ hV hφ hspan hx κ hκ hz d₀ d₁`: assume the support
  condition `hV` as above, that `φ` is a section (`IsSection`), and
  `HasFiniteSliceSpan A₀ A₁ φ` (`hspan`). If `x` is trivial at the infinite places, `κ` is
  unitary at every infinite place and `z` represents the slice at `x ι_∞(κ)`, then for all finite
  elements `d₀`, `d₁` the joint coefficient of the finite translate
  `(finiteRepresentation d₀ ⊗ finiteRepresentation d₁) (sliceTensorLift A₀ A₁ z)` lies in the
  range of `PairFinite ⊗ ⨂_i V_i`. *Proof.* `exists_compact_translate_of_representsSlice` (which
  uses `IsSection` and `hspan`) writes `z` as a scaled finite Levi translate of a tensor `z₀`
  representing the slice at a compact point; then apply
  `pairDecomposition_translate_mem_of_compact`.
