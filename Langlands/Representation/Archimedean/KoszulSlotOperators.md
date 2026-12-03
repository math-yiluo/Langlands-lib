# The action of `𝔤𝔩_n` on forms evaluated on matrix units

An `r`-form on `𝔤𝔩_n(ℂ)` with values in a representation `V` is determined by its values on
`r`-tuples of matrix units `E_{ab}`. This module works with arbitrary functions
`g : (Fin r → Fin n × Fin n) → V` of `r` index pairs as such value tables, and defines the
action of `𝔤𝔩_n` on them: the representation on `V` tensored with the coadjoint action on each
argument. With these operators the later modules express the Kostant identity
(`KoszulKostantIdentity`) and the weight analysis of harmonic forms (`KoszulHarmonicCore`)
without multilinear algebra. All declarations are in namespace `Langlands.Archimedean`; the
families `e` and the notions `IsGLFamily`, `wt`, `SameBlock`, `IsUnitaryFamily` are those of
`GLMatrixUnitFamily`, and `tupleWeight` is from `WeightMajorizationSquare`.

## Sums and commuting families

- `IsGLFamily.add`, `IsGLFamily.sum`: a sum of families satisfying the `𝔤𝔩_n` relations that
  commute with each other satisfies them.

## The coadjoint action on one argument

- `slotOp i j φ (a, b) = δ_{bi} φ(a, j) - δ_{aj} φ(i, b)` for `φ : Fin n × Fin n → X`: reading
  `φ(a, b)` as `φ(E_{ab})` for a linear form `φ` on `𝔤𝔩_n`, this is
  `(E_{ij} · φ)(E_{ab}) = -φ([E_{ij}, E_{ab}])`.
- `slotOp_gl`: the `𝔤𝔩_n` relations for `slotOp`; `slotOp_slotOp_comm`: the actions on two
  different variables commute; `slotOp_map`, `slotOp_add`, `slotOp_zero`, `slotOp_smul`:
  additivity and compatibility with additive maps.

## Operators on forms

For `r` arguments and `V` a complex vector space:

- `slotTupleOp m i j`: `slotOp i j` acting on the `m`-th argument
  (`slotTupleOp_apply`: `(slotTupleOp m i j g) y = slotOp i j (α ↦ g (update y m α)) (y m)`).
  `isGLFamily_slotTupleOp`; `commute_slotTupleOp`: the actions on distinct arguments commute.
- `tupleOp i j = ∑_m slotTupleOp m i j`, written `θ_{ij}`, the action on all arguments
  (`tupleOp_apply`, `isGLFamily_tupleOp`). `tupleOp_self_apply`:
  `θ_{kk} g y = -⟨y⟩_k g y`, where `⟨y⟩ = tupleWeight y`.
- `formOp e i j = e_{ij} ∘ g + θ_{ij}`, written `Δ_{ij}`:
  `(Δ_{ij} g) y = e_{ij} (g y) + ∑_m slotOp i j (α ↦ g (update y m α)) (y m)` (`formOp_apply`).
  `commute_compLeft_tupleOp`: operators applied pointwise to the values commute with `θ_{ij}`;
  hence `isGLFamily_formOp`: if `e` satisfies the `𝔤𝔩_n` relations, so does `Δ`.
- `formOp_self_apply`: `(Δ_{kk} g) y = e_{kk} (g y) - ⟨y⟩_k g y`; `mem_wt_formOp_iff`: `g` has
  weight `μ` for `Δ` exactly when every value `g y` has weight `μ + ⟨y⟩` for `e`.

## Alternating and block-supported forms

- `IsAltForm g`: `g (y ∘ π) = sign(π) g y` for every permutation `π` of the arguments.
- `IsBlockSupported A g`: `g y = 0` unless every argument `y m = (a, b)` has `a ∈ A` and
  `b ∉ A`. For `A = {a | a < p}` these are the forms on the upper right block `𝔭⁺`.
- `IsAltForm.formOp`: `Δ_{ij}` preserves alternating forms. `IsBlockSupported.formOp`:
  `Δ_{ij}` preserves block-supported forms when `i`, `j` lie in the same block, since the
  coadjoint action of the block subalgebra preserves the index pairs `(a, b)` with `a ∈ A`,
  `b ∉ A`.

## Sums over one argument

- `sum_eq_sum_of_sum_update`: two functions of `r`-tuples have the same total sum if their sums
  along each line on which only the `m`-th entry varies agree (split the tuple at `m` with
  `Fin.insertNthEquiv`).
- `sum_ite_snd_eq`, `sum_ite_fst_eq`: sums over index pairs restricted to a fixed second or
  first coordinate.

## The inner product of forms

For `V` a complex inner product space:

- `inner_ite_left`, `inner_ite_right`: inner products with a conditional vector.
- `sum_inner_slotOp`: `∑_β ⟪slotOp j i φ β, ψ β⟫ = ∑_β ⟪φ β, slotOp i j ψ β⟫`: the coadjoint
  action of `E_{ji}` is adjoint to that of `E_{ij}` for the inner product with orthonormal basis
  the matrix units.
- `formInner g h = ∑_y ⟪g y, h y⟫`, the inner product of value tables.
  `formInner_tupleOp`: `θ_{ji}` is adjoint to `θ_{ij}` (one argument at a time, with
  `sum_eq_sum_of_sum_update` and `sum_inner_slotOp`).
- `formInner_formOp`: if `e` is unitary (`e_{ij}^* = e_{ji}`), then `Δ_{ji}` is adjoint to
  `Δ_{ij}`: `formInner (Δ_{ji} g) h = formInner g (Δ_{ij} h)`.
- `formInner_self`: `formInner g g = ∑_y ‖g y‖²`; `eq_zero_of_sum_formInner_self`: if
  `∑_{p ∈ s} formInner (h p) (h p) = 0` then every `h p`, `p ∈ s`, is `0`.
- `compLeft_apply_apply`: pointwise application of an operator to the values.
