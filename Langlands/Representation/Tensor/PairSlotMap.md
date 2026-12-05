# Inserting a two-factor tensor into two slots of a finite tensor

Setting: `R` is a commutative semiring, `V i` (for `i` in a type `ι` with decidable
equality) and `W j` (for `j : Fin 2`) are `R`-modules, `w i ∈ V i` are fixed vectors, `a ≠ b`
are two indices of `ι`, and `e₀ : W 0 → V a`, `e₁ : W 1 → V b` are linear maps. Tensor
products are Mathlib's `PiTensorProduct`.

## Declarations

- `pairSlotMultilinear w hab e₀ e₁`: the multilinear map on `∏ W j` sending `v` to the pure
  tensor whose entry in slot `a` is `e₀ (v 0)`, in slot `b` is `e₁ (v 1)`, and in every other
  slot `i` is `w i`. Additivity and homogeneity in `v 0` and `v 1` are those of `tprod` in
  slots `a` and `b`.
- `pairSlotMap w hab e₀ e₁`: the induced linear map `⨂ W j → ⨂ V i`.
- `pairSlotMap_tprod`: its value on a pure tensor, as above.
- `pairSlotMap_tprod_of_eq`: if `e₀ (v 0) = w a` and `e₁ (v 1) = w b`, then the pure tensor of
  `v` is sent to the pure tensor of `w`.
- `pairSlotMap_comp`: let `L₂` act on pure tensors of `⨂ W j` by factorwise linear maps
  `A₂ j`, and `L` on pure tensors of `⨂ V i` by factorwise maps `A i`. Suppose `A i` fixes
  `w i` for `i ∉ {a, b}`, `A a ∘ e₀ = e₀ ∘ A₂ 0` and `A b ∘ e₁ = e₁ ∘ A₂ 1`. Then
  `pairSlotMap (L₂ z) = L (pairSlotMap z)` for every `z`. The two linear maps agree on pure
  tensors by a slotwise comparison, hence everywhere (`PiTensorProduct.ext`).

## Origin

This is elementary multilinear algebra. It serves to restrict a tensor product of block
representations to the factors of two blocks while the other factors are held at fixed
vectors.
