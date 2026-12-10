# The root space decomposition of a θ-stable Cartan subalgebra

Let `𝔥` be a θ-stable Cartan subalgebra (`IsThetaStableCartan`) of the Lie algebra `𝔤` of
`R : RealReductiveGroup 𝔸 G`. Write `𝔥_ℂ ⊆ 𝔤_ℂ` for the image of `ℂ ⊗ 𝔥` and
`𝔤_α = R.cartanRootSpace 𝔥 α` for the root spaces. The module proves the standard root space
decomposition: `𝔤_ℂ` is the direct sum of `𝔥_ℂ` and the root spaces `𝔤_α` of the roots `α`.

## Semisimplicity of `ad(1 ⊗ Y)`

`ad_sub_smul_eq_zero_of_sq`: let `𝔥` be abelian and stable under `†` (`daggerLie`), let `Y ∈ 𝔥`,
`c ∈ ℂ` and `N = ad(1 ⊗ Y) − c`. If `N² X = 0` then `N X = 0`. Here `τ = complexDagger` and
`T = complexTraceForm`. The proof uses the form `(X, Z) ↦ T(X, τ Z)`, whose real part is
positive definite (`complexTraceForm_complexDagger_ne_zero`, restated as
`eq_zero_of_complexTraceForm_complexDagger`). For this form, `N` has adjoint
`N' = ad(1 ⊗ Y†) − c̄` (`complexTraceForm_lie_complexDagger`). `N` and `N'` commute because `Y`
and `Y†` lie in the abelian algebra `𝔥`. Put `y = N X`, so that `N y = 0`. Then
`T(N' y, τ N' y) = T(y, τ N N' y) = T(y, τ N' N y) = 0`, so `N' y = 0`. Finally
`T(N X, τ N X) = T(X, τ N' y) = 0`, so `N X = 0`. An induction
(`apply_eq_zero_of_pow_apply_eq_zero`) extends this from `N²` to every power of `N`. Hence
the generalized eigenspaces of `ad(1 ⊗ Y)` are eigenspaces (`maxGenEigenspace_le_eigenspace`)
when `𝔥` is θ-stable: such an `𝔥` is `†`-stable (`daggerLie_mem_of_isThetaStableCartan`) and
abelian (`lie_eq_zero_of_isCartanSubalgebra`).

## Simultaneous eigenspaces

For `χ : 𝔥 → ℂ`, `cartanGenWeightSpace R 𝔥 χ` is the intersection over `Y ∈ 𝔥` of the generalized
eigenspaces of `ad(1 ⊗ Y)` for `χ(Y)`. The operators `ad(1 ⊗ Y)` commute (`commute_ad_one_tmul`),
so Mathlib's results on commuting families give the following:

* `iSupIndep_cartanGenWeightSpace`: these spaces are independent
  (`Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo`), and therefore so are the root
  spaces of distinct functionals (`iSupIndep_cartanRootSpace_comp`, for an injective family `r`
  of functionals).
* `top_le_range_sup_iSup_cartanRootSpace`: these spaces span `𝔤_ℂ`
  (`Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute`).

By semisimplicity, `ad(1 ⊗ Y)` acts on `cartanGenWeightSpace R 𝔥 χ` by the scalar `χ(Y)`
(`lie_eq_smul_of_mem_cartanGenWeightSpace`). If the space is nonzero, `χ` is therefore `ℝ`-linear
(`exists_eq_of_cartanGenWeightSpace_ne_bot`) and the space lies in the root space `𝔤_χ`. The
space for `χ = 0` lies in `𝔥_ℂ`. That is because `𝔤_0 ⊆ 𝔥_ℂ` (`cartanRootSpace_zero_le_range`): write
`Z ∈ 𝔤_0` as `1 ⊗ U + i ⊗ V` with `U, V ∈ 𝔤`. Then `U` and `V` commute with `𝔥`, so they lie in
`𝔥` because a Cartan subalgebra is self-normalizing. Conversely, `𝔥_ℂ` lies in the space for
`χ = 0` (`range_le_cartanGenWeightSpace_zero`, since `𝔥` is abelian).

The module therefore proves the following for a family `r : ι → (𝔥 →ₗ[ℝ] ℂ)`:

* `disjoint_range_iSup_cartanRootSpace`: if no `r i` is `0`, then `𝔥_ℂ ∩ Σ_i 𝔤_{r i} = 0`.
* `top_le_range_sup_iSup_cartanRootSpace`: if every root is some `r i`, then
  `𝔤_ℂ = 𝔥_ℂ + Σ_i 𝔤_{r i}`.
