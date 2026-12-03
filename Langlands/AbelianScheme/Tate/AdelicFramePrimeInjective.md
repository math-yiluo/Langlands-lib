# Injectivity of prime extraction in local adelic-frame coordinates

Let `B` be an abelian scheme over `S` with a geometric point `s`, let `D` be a
`ℚ`-algebra acting on `B` up to isogeny through `i`, and let `V` be a
`D`-module. An adelic frame `η : 𝔸_f ⊗ V ≃ V_f(B)` (the Library's
`AdelicFrame`) identifies the finite-adelic module with the rational full Tate
module of `B` at `s`. For a finite place `v` of `ℚ` with residue
characteristic `p`, the Library's `localFrameToPrime B h i V s v η` is the
`ℚ`-linear map `ℚ_v ⊗ V → V_p(B)` obtained from `η` and extraction of the
`p`-component.

## Results

* `finiteAdeleSingle v c` is the finite adele with entry `c` at `v` and `0`
  elsewhere (`RestrictedProduct.single`), with `finiteAdeleSingle_apply_self`
  and `finiteAdeleSingle_apply_of_ne`; consequently evaluation of finite adeles
  at a place is surjective (`finiteEvaluation_surjective`).
* `frameEvaluation V v` is evaluation of the adelic coefficients at `v`,
  `𝔸_f ⊗ V → ℚ_v ⊗ V`. Multiplying the coefficients by the idempotent
  `e_v = finiteAdeleSingle v 1` does not change the evaluation at `v`
  (`frameEvaluation_idempotent_self`) and kills the evaluation at every other
  place (`frameEvaluation_idempotent_of_ne`).
* `localFrameToPrime_injective`: for every adelic frame `η` and every finite
  place `v`, `localFrameToPrime B h i V s v η` is injective.

## Proof of injectivity

Let `z ∈ ℚ_v ⊗ V` map to `0`. Write `z` as the evaluation at `v` of some
`x ∈ 𝔸_f ⊗ V` (surjectivity of evaluation and right exactness of the tensor
product), and put `x' = e_v x`. Then `x'` has the same evaluation `z` at `v`
and evaluation `0` at every other place. By the Library's
`localFrameToPrime_evaluation`, the `p`-component of `η x'` is the image of the
evaluation of `x'` at the place above `p`, so it vanishes for every prime `p`:
at `v` because `z` maps to `0`, elsewhere because the evaluation is `0`. The
rational full Tate module is the restricted product of its prime components
(`rationalRestrictedProductEquiv`, injective), so `η x' = 0`, hence `x' = 0`
since `η` is an equivalence, and `z`, the evaluation of `x'` at `v`, is `0`.

## Origin

This is a derived compatibility of adelic frames of Tate modules with their
prime components, using only the decomposition
`V_f(B) = ∏' V_p(B)` and the idempotents of the finite adeles.
