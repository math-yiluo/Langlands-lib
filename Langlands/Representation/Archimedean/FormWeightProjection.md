# Weight projections of forms

For a family `f` on a finite-dimensional complex inner product space `W`, `formProj f μ`
projects functions of `r` index pairs onto their weight components for the action
`Δ = formOp f`. If `f` is unitary and satisfies the `𝔤𝔩_n` relations, these projections commute
with `kostantOp A (formOp f)`. Under the hypothesis `IsRegularWeightFamily f l`, the
projections over the finite box `formBox l r` sum to the original function by
`IsRegularWeightFamily.sum_formProj`. All declarations are in namespace
`Langlands.Archimedean`. Write `⟨y⟩` for `tupleWeight y`.

## Roots and tuple weights

- `rootVec_self`, `rootVec_swap`, `rootVec_sub_rootVec_left`, `rootVec_sub_rootVec_right`,
  `rootVec_ne_zero`: identities for `rootVec i j = e_i - e_j`.
- `tupleWeight_eq_sum`: `⟨y⟩ = ∑_m rootVec (y m).1 (y m).2`; `tupleWeight_comp_perm`: invariance
  under permuting the tuple; `tupleWeight_update`: replacing `y m` by `(a, b)` changes `⟨y⟩` by
  `rootVec a b - rootVec (y m).1 (y m).2`; `tupleWeight_bounds`: `|⟨y⟩_k| ≤ r`.
- `sum_tupleWeight_of_forall`: if every `y m = (a, b)` has `a ∈ A`, `b ∉ A`, then
  `∑_{i ∈ A} ⟨y⟩_i = r`.

## Slot operators and submodules

- `slotOp_congr`: `slotOp i j φ β` depends only on the two values of `φ` it reads.
- `slotOp_mem`: if all values of `φ` lie in a submodule `S`, so does `slotOp i j φ β`.

## Weight projections

- `wtProj f ν`: the orthogonal projection onto `wt f ν` (`wtProj_apply`, `wtProj_mem`,
  `wtProj_eq_self`).
- `IsUnitaryFamily.wtProj_eq_zero`: it kills the weight spaces of other weights (they are
  orthogonal, `IsUnitaryFamily.inner_eq_zero_of_mem_wt`).
- For a unitary `𝔤𝔩_n` family, `IsGLFamily.apply_wtProj` gives
  `f_{ij} ∘ P_ν = P_{ν + rootVec i j} ∘ f_{ij}`. The vector
  `f_{ij}(P_ν v)` has weight `ν + rootVec i j`, and `f_{ij}(v - P_ν v)` is orthogonal to that
  weight space because the adjoint `f_{ji}` maps it into `wt f ν`.
- For a unitary family satisfying `wtDom f l = ⊤` (the integer weight spaces dominated by `l`
  span `W`), `sum_wtProj` gives `∑_{ν ∈ T} P_ν v = v` whenever the finite set `T` contains the
  weight of every nonzero weight vector. These weight spaces are orthogonal and their span
  contains `v`.

## Weight projections of forms

- `formProj f μ`, written `Π_μ`: `(Π_μ g) y = P_{μ + ⟨y⟩} (g y)` (`formProj_apply`). By
  `mem_wt_formOp_iff`, `Π_μ g` has weight `μ` for `Δ` (`formProj_mem_wt`).
- `IsAltForm.formProj`, `IsBlockSupported.formProj`: `Π_μ` preserves alternating and
  block-supported functions (`⟨y⟩` is invariant under permutations of `y`).
- For a unitary `𝔤𝔩_n` family, `IsGLFamily.formProj_formOp` and `IsGLFamily.formProj_mul_formOp` give
  `Π_{μ + rootVec i j} Δ_{ij} = Δ_{ij} Π_μ`, from `IsGLFamily.apply_wtProj` on the values and
  `tupleWeight_update` on the arguments.
- Under the same hypotheses, `IsGLFamily.commute_formProj_formOp_self` and
  `IsGLFamily.commute_formProj_formOp_mul` give commutation with `Δ_{kk}` and `Δ_{ij} Δ_{ji}`.
  Their combination gives `IsGLFamily.commute_formProj_kostantOp` for `kostantOp A Δ`
  from `KoszulKostantIdentity`.

## The box of weights

Suppose `IsRegularWeightFamily f l` holds, as defined in `SpecialLinearRegularWeights`.

- `formBox l r`: the weights `μ` with `|μ_k| ≤ 2 ∑_j |l_j| + r` for all `k`.
- `IsRegularWeightFamily.sub_tupleWeight_mem_formBox`: if `x ≠ 0` has weight `ν`, then
  `ν - ⟨y⟩ ∈ formBox l r` for every tuple `y` of `r` pairs. The weight `ν` is majorized by `l`
  (`isMajorizedBy_of_mem_wt`), so `-2 ∑ |l_j| ≤ ν_k ≤ ∑ |l_j|` (`IsMajorizedBy.neg_le`,
  `IsMajorizedBy.le_sum_abs`), and `|⟨y⟩_k| ≤ r`.
- `IsRegularWeightFamily.mem_formBox_of_apply_ne_zero`: a function of weight `μ` for `Δ` with a
  nonzero value has `μ ∈ formBox l r`.
- `IsRegularWeightFamily.sum_formProj` (**weight decomposition of forms**):
  `∑_{μ ∈ formBox l r} Π_μ g = g`, by `sum_wtProj` at each `y`.
