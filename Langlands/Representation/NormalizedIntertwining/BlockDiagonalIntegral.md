# Intertwining integrals of block-diagonal permutations in stages

Let `w = blockDiagonalPermutation B S σ` permute the inner blocks of every outer block `g` by
`σ g`, let `δ g` be admissible blocks of the inner shapes and `u g` inner parameters. This
module computes the weak intertwining integral of `w` (Mœglin–Waldspurger §I.1, printed
p. 607; `IsIntertwiningIntegral`, in the coordinates of `isIntertwiningIntegral_iff_coordinates`)
on sections induced in stages (`coarseStagesEquiv`, module `BlockDiagonalStages`).

## Weak integrals of pure tensors

`hasIntegral_tprod_of_admissible`: let `ρ_i` be admissible representations of topological
groups in which compact open subgroups are cofinal, and let `f_i` have weak integral `v_i`
for σ-finite measures `μ_i`. Then `x ↦ ⊗_i f_i(x_i)` has weak integral `⊗_i v_i` for the
product measure and the external tensor product representation. The smooth dual of the
tensor product is spanned by pure tensors of smooth functionals
(`FiniteTensor.smoothDualTensorMap_surjective`, which uses admissibility); on a pure tensor of
functionals the integrand is a product of integrable scalar functions, and the integral of a
product over a product measure is the product of the integrals
(`integral_fintype_prod_eq_prod`).

## The integrand in stages

- `blockDiagonalRadicalLevi B S σ x` is the Levi point `(w_g⁻¹ n_g(x_g))_g` of `B`, built from
  the Weyl representatives and inversion radicals of the `σ g` at the coordinates of `x` in
  outer block `g`.
- `weylInv_mul_inversionRadical_blockDiagonal`: `w⁻¹ n(x)` is the block-diagonal embedding of
  that Levi point (`weylRepresentative_blockDiagonal`, `inversionRadical_blockDiagonal`).
- `determinantNorm_blockDiagonalRadicalLevi`: its blocks have determinant norm `1`; Weyl
  representatives lie in the maximal compact subgroup and inversion radicals are unipotent
  (`determinantNorm_inversionRadical`).
- `flattenCoefficientTensor_comp_external`: regrouping the inner tensors into the flattened
  tensor intertwines the product of the inner Levi actions with the flattened Levi action,
  through `flattenedLeviProductEquivContinuous`.

## The integral in stages

- `hasIntegral_blockDiagonal_tprod`: for a pure tensor `⊗_g φ_g` of inner sections, the
  function `x ↦ stagesTensorEvaluation u (blockDiagonalRadicalLevi x) (⊗_g φ_g)` has weak
  integral, for the product of `μ` over the inversion coordinates of `w`, equal to the regrouped
  tensor of the values at `1` of the inner integrals `A g (φ_g)`, reindexed to the source order.
  The proof applies the tensor lemma to the inner integrals at `1`
  (`isIntertwiningIntegral_iff_coordinates`), maps the result by the regrouping intertwiner,
  and changes variables by `measurePreserving_blockDiagonalInversionCoordinateFunctions`.
- `innerIntegralValue` and `stagesIntegralValue` package the inner values at `1` and their
  regrouped tensor as linear maps; `hasIntegral_blockDiagonal` extends the pure-tensor case to
  every outer tensor by linearity (`PiTensorProduct.induction_on`).
- `blockDiagonal_integral_value`: if `Af` is the intertwining integral of `w` at the flattened
  parameter and the `A g` are the inner intertwining integrals at `u g` (for a σ-finite measure
  on a field that is a Borel space), then for every section `F'` of the outer induction of the
  inner inductions and every `x`, the value of `Af (coarseStagesEquiv F')` at `x`, reindexed to
  the source order, is `stagesIntegralValue` applied to the value of `F'` at `x`. The fine
  integrand at `w⁻¹ n(y) x` is computed by `coarseStages_eval_levi`, and weak integrals into a
  smooth representation are unique (`SmoothWeakIntegral.HasIntegral.unique`).
