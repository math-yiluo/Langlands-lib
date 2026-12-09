# Restricted tensor products of genuine local functions on the adelic cover

The module `Langlands.Covering.KazhdanPatterson.KPPlaceSetRestrictedTensor` defines the restricted
tensor product `f = ⊗_i F_i` of local functions on the local covers of a restricted product
cocycle `D` (`RestrictedProductCocycleData`, with local covers `Ẽ_i`, lifted levels `L_i` and the
surjection `D.coverMap` from the restricted product of the `Ẽ_i` onto the adelic cover). This is the
pure tensor `f = ⊗_v f_v` of local functions, as in the space `V(S)` of Kazhdan and Patterson
(*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2, p. 119).
All declarations are in the namespace
`Langlands.KazhdanPatterson.RestrictedProductCocycleData`.

## Genuine local factors

- `IsGenuineLocalFactors χ F` (structure), for a character `χ : A →* ℂˣ` of the coefficient group
  and functions `F i : Ẽ_i → ℂ`: every `F i` is genuine for `χ`,
  `F i (inl a * g) = χ(a) F i g`, and for almost all `i` (outside a finite set) `F i = 1` on `L_i`.
- `IsGenuineLocalFactors.hasFiniteMulSupport` (theorem): along every element `x` of the restricted
  product of the local covers, `F i (x i) = 1` for almost all `i`, so `∏ᶠ_i F i (x i)` is a finite
  product.
- `IsGenuineLocalFactors.finprod_eq_of_coverMap_eq` (theorem): if `D.coverMap x = D.coverMap y`,
  then `∏ᶠ_i F i (x i) = ∏ᶠ_i F i (y i)`. The two families differ by a family `(inl a_i)` of central
  elements with `∏ a_i = 1`, so by genuineness the two products differ by the factor
  `χ(∏ a_i) = 1`.

## The restricted tensor product

- `restrictedTensor D F`: the function on the adelic cover whose value at `g` is
  `∏ᶠ_i F i (x i)` for a chosen family `x` with `D.coverMap x = g`;
  `IsGenuineLocalFactors.restrictedTensor_coverMap` states `f(D.coverMap x) = ∏ᶠ_i F i (x i)` for
  every family `x`.
- `IsGenuineLocalFactors.restrictedTensor_mul_coverMap` (theorem): right invariance. If every
  `F i` is right invariant under a set `M i` and `x i ∈ M i` for every `i`, then
  `f(g · D.coverMap x) = f(g)`.
- `IsGenuineLocalFactors.restrictedTensor_coverMap_mul` (theorem): left law. If
  `F i (k g) = λ_i(k) F i g` for `k ∈ M i`, `x i ∈ M i` for every `i`, and `λ_i(x i) = 1` for almost
  all `i`, then `f(D.coverMap x · g) = (∏ᶠ_i λ_i(x i)) f(g)`.
- `IsGenuineLocalFactors.restrictedTensor_inl_mul` (theorem): `f` is genuine for `χ`,
  `f(inl a · g) = χ(a) f(g)`.
