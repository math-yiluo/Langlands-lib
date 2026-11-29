# Actual completion coordinates at a split place

Module `Langlands.BaseChange.SplitPlaceCompletionCoordinates`, namespace
`Langlands.BaseChange`. It contains

- the proposition `SplitPlaceCompletionCoordinatesStatement.{u, v}` and its proof
  `splitPlaceCompletionCoordinates`;
- `exists_eval_of_algHom_pi`: an `A`-algebra homomorphism from `A^l = Fin l → A` to a field
  `B` over a field `A` is `x ↦ algebraMap A B (x i)` for some coordinate `i`;
- `exists_placeEnumeration_of_splitTensor`: for any isomorphism of `K_p`-algebras
  `e : K_p ⊗_K L ≃ K_p^l`, there is an enumeration `ι : Fin l ≃ FinitePlacesAbove L p` with
  `finiteTensorMap p y (ι i) = algebraMap K_p L_{ι i} (e y i)` for all `y` and `i`;
- `generalLinear_tensorComponent_eq`: the same identity on general linear groups. The map
  `GL_n(K_p ⊗_K L) → GL_n(L_{ι i})` given by the `ι i`-component of `finiteTensorMap p` is
  the `i`-th coordinate of `e` followed by the completed inclusion.

## Statement

Let `K : Type u` and `L : Type v` be number fields with `L` a `K`-algebra, `p` a finite place
of `K`, and `σ : L ≃ₐ[K] L`. Suppose `L` is cyclic-shift split at `p`
(`TraceFormula.IsCyclicShiftSplit K L K_p σ l`): some `K_p`-algebra isomorphism
`K_p ⊗_K L ≃ K_p^l` carries `id ⊗ σ` to `x ↦ x ∘ finRotate l`. Then there are an enumeration
`ι` of the actual places of `L` above `p` by `Fin l` and a `K_p`-algebra isomorphism
`Θ : K_p ⊗_K L ≃ K_p^l` with two properties:

- the `i`-th coordinate of `Θ`, followed by the completed inclusion `K_p → L_{ι i}` (the
  scoped `FiniteExtension` algebra structure), is the `ι i`-component of the Library's
  `finiteTensorMap p`;
- `Θ` carries `id ⊗ σ` to the forward cyclic shift `splitCyclicShift K_p l`, so that
  `Θ((id ⊗ σ) y) i = Θ y (i + 1)` with indices modulo `l`.

So the abstract split coordinates of the hypothesis are the actual completions above `p`, and
`σ` acts on them as the forward shift. Arthur–Clozel 1989, Chapter 1, §5 (printed p. 48)
writes the split algebra this way: `E = E₁ × ⋯ × E₁` with `σ(x₁, …, x_m) = (x₂, …, x_m, x₁)`.
This is the convention of the Library's `Langlands.BaseChange.SplitPlace`.

## Proof

`exists_eval_of_algHom_pi`: let `δ_i` be the coordinate idempotents of `A^l`. They sum to `1`,
so some `f(δ_i)` is nonzero. Since `δ_i² = δ_i` and `B` is a field, `f(δ_i) = 1`. From
`δ_i x = δ_i · x_i` one gets `f x = algebraMap A B (x i)`.

`exists_placeEnumeration_of_splitTensor`: by the Library's `completedTensorComparison`,
`finiteTensorMap p` is an isomorphism `K_p ⊗_K L ≃ ∏_{w | p} L_w`. Composing with `e⁻¹` gives
an isomorphism `g : K_p^l ≃ ∏_w L_w`. For each place `w`, the `w`-component of `g` is a
`K_p`-algebra homomorphism to the field `L_w`. By the first lemma it is evaluation at a
coordinate `idx w` followed by the completed inclusion. The map `idx` has two properties:

- it is injective: if `idx w = idx w'` with `w ≠ w'`, the preimage under `g` of the idempotent
  `Pi.single w 1` would have coordinate `idx w` equal to both `1` and `0`;
- it is surjective: if `j` were not attained, `g (Pi.single j 1)` would vanish.

So `idx` is a bijection; `ι` is its inverse. The identity follows from `g (e y) = finiteTensorMap p y`.

`splitPlaceCompletionCoordinates` takes `Θ = e` from the split hypothesis and `ι` from the
previous lemma. The shift property is the hypothesis, rewritten with `splitCyclicShift_apply`.
