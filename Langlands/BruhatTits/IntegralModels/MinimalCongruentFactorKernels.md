# Special-fibre kernels between the factor models of `G(K)ᵐᶜ_{x,r}`

Module `Langlands.BruhatTits.IntegralModels.MinimalCongruentFactorKernels`,
namespace `Langlands.BruhatTits.IntegralModels`.
All declarations are at an arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field, `K = inertiaFixedField F`, `𝒪 = fixedFieldIntegers F`,
`H` an affine group over `K` with building data `B` whose centralizer `Z` of the maximal split
torus is a torus (`hT`), and `E` a zero datum whose torus inclusion `E.i` represents that
centralizer (`hrep`). `B.minimalCongruentFactorSet hT x r o` is the factor set at depth `r` of
the index `o` of a torus/root model family: the image `j(T(K)ᵐᶜ_r)` for `o = none`, and the
root block `U_{a,x,r} U_{2a,x,r}` for `o = some a` (module `KPMinimalCongruentMoyPrasadProduct`).
For a model homomorphism `f`, `kernel f.specialFibreMap` is the scheme-theoretic kernel of the
induced map of special fibres.

## Statements

- `specialFibreKernel_properties_of_integralPoints_eq`: if `N` is smooth and `N'` has the same
  integral points, the special-fibre kernel of any `f : N' → N` extending the identity is
  smooth, connected and unipotent (it is trivial).
- `minimalCongruentTorusFactor_kernel_properties`: assuming
  `MinimalCongruentKernelImageStatement` (Kaletha–Prasad, *Bruhat–Tits theory: a new approach*
  (2023), Proposition B.10.15, module `TorusFiltration.KernelImage`), for `r ≤ s` and smooth
  models `N`, `N'` of the torus of `E` with `E.i(N(𝒪)) = j(T(K)ᵐᶜ_r)` and
  `E.i(N'(𝒪)) = j(T(K)ᵐᶜ_s)`, every `f : N' → N` extending the identity has smooth, connected,
  unipotent special-fibre kernel.
- `specialFibreKernel_isAffineHom`: the special-fibre kernel of a homomorphism of models of a
  group over `K` is affine.
- `TorusRootModelFamilyData.minimalCongruentFactor_kernel_properties`: assuming
  `MinimalCongruentKernelImageStatement` and `MultipliableRootBlockKernelStatement` (module
  `MinimalCongruentFactorModels`), for every index `o` of a torus/root model family over
  `{x}`, `r ≤ s`, smooth models `N`, `N'` of the factor group with geometrically connected
  fibres whose integral points map onto the factor sets at depths `r` and `s`, and every
  `f : N' → N` extending the identity, the special-fibre kernel is smooth, affine, connected
  and unipotent.

## Implemented proof

For equal integral points, smooth extension in the opposite direction and `Iso.ofHoms` show
that `f` is an isomorphism, so its special-fibre map is an isomorphism with trivial kernel
(`smooth_isAffineHom_kernel_of_isIso`, `connectedSpace_kernel_of_isIso`,
`isUnipotent_trivial`).

For the torus factor, `E.i = e ≫ j` for the comparison isomorphism `e` from the torus of `E` to
`Z`, and `j` is injective on rational points, so the retargeted models `N.retarget e` and
`N'.retarget e` have integral points `T(K)ᵐᶜ_r` and `T(K)ᵐᶜ_s`. If `r = s` the first statement
applies. If `r < s`, they are isomorphic, by smooth extension and `Iso.ofHoms`, to the minimal
congruent models of `Z` at depths `r` and `s`, and `f` is a homomorphism between the retargeted
models with the same underlying morphism. `IntegralModel.Iso.specialFibreKernel_properties`
transfers the conclusion of `MinimalCongruentKernelImageStatement` for
`minimalCongruentModelHom`; of that conclusion only the smoothness, connectedness and
unipotence of the kernel are used.

For a root index `some a`: if `2a` is a root, `MultipliableRootBlockKernelStatement` applies
directly. Otherwise the factor sets are `U_{a,x,r}` and `U_{a,x,s}`
(`minimalCongruentFactorSet_some_of_not_mem`, module `MinimalCongruentIntersections`), the models form
`RootFiltrationModelData` presentations, and `unramifiedRootDepthKernel` (KP Lemma C.5.3)
applies. For affineness, the structure morphism of the kernel is the kernel inclusion, a
closed immersion because the special fibre of the target is affine, followed by the affine
structure morphism of the special fibre of the source.
