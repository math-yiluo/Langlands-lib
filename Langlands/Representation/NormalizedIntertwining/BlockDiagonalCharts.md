# Compact charts of induction in stages

This module collects the chart-level facts needed to show that a family of operators built in
stages from rational families of the inner blocks is again a rational family (module
`BlockDiagonalFamily`).

## Polynomial families

In `Langlands.Plancherel.UnramifiedOperatorFamily`, for a set `Ω` of unramified characters:

- `IsPolynomialOn.tprod`: the pure tensor `χ ↦ ⊗_g f_g(χ)` of finitely many polynomial vector
  families is polynomial; expanding each factor in its finite presentation gives a finite sum
  of products of regular functions times fixed pure tensors.
- `IsPolynomialOperatorOn.piTensorMap`: the tensor product `χ ↦ ⊗_g A_g(χ)` of polynomial
  operator families is polynomial (check on pure tensors, extend by linearity).
- `IsPolynomialOn.comp_finiteRange`: if `Z : X → V` takes finitely many values and `A` is a
  polynomial operator family, then `χ ↦ (x ↦ A(χ)(Z x))` is a polynomial family of functions
  on `X`; it is a finite sum over the values `z` of `Z` of the polynomial families `A(χ) z`
  placed on the fibres of `Z`.

## Parameter characters of the inner blocks

- `blockParameterInclusion T B S g` sends parameters of the inner blocks of `g` to flattened
  parameters, extended by `1` outside the outer block `g`. It maps the common norm kernel into
  the common norm kernel (`blockParameterInclusion_mem_kernel`).
- `projectCharacter T B S g` is the resulting pullback of parameter characters
  (`Unnormalized.characterPullback`), and `projectCharacter_parameterPoint` says that it sends
  the parameter character of `u'` to that of the inner parameters
  `j ↦ u' (e ⟨g, j⟩)`.

## Finite range of compact restrictions

`compactRestriction_range_finite`: the compact restriction of a section of `I(π, s)` takes
finitely many values. It is locally constant (the section is right invariant under an open
subgroup, `exists_openSubgroup_inducedEval_mul`) on the compact group `K`.

## The forward chart of induction in stages

For an outer tensor of inner sections, `innerChartTensor` restricts every inner function to
its maximal compact subgroup, and `doubleChart u F'` is the function
`k ↦ innerChartTensor (value of F' at k)` on the maximal compact subgroup of `GL_N`.

`stagesForwardChart` is the linear map from the compact chart of the flattened datum to such
functions, computed at the inner parameters `0`: extend a compact restriction to a section at
the flattened parameter `0` (a linear left inverse of the injective `compactRestriction`),
apply `coarseStagesEquiv⁻¹`, and take the double chart.

`doubleChart_stages`: for every inner parameter `u` and every section `f` of the flattened
induction at `flatParameter u`, the double chart of `coarseStagesEquiv⁻¹ f` equals
`stagesForwardChart (compactRestriction f)`. Thus the double chart of a section in stages
depends only on its compact restriction, not on the inner parameters. The proof applies
`coarseStages_symm_extendParameter` (module `BlockDiagonalFlat`) from `u` to `0` and uses that
`extendParameter` preserves compact restrictions.
