# KP Proposition 8.5.18 at constant depths over the maximal unramified integers

Module `Langlands.Geometry.Building.KPMoyPrasadUnramifiedKernelProof`,
namespace `Langlands.Geometry.Building`.
All declarations are at an arbitrary universe `u`.

## Statements

`unramifiedMoyPrasadKernel : UnramifiedMoyPrasadKernelStatement` proves the statement of the
module `KPMoyPrasadUnramifiedModelStatements`, which is Kaletha–Prasad, *Bruhat–Tits theory: a
new approach* (2023), Proposition 8.5.18 (printed p. 319) for the constant concave functions
`r ≤ s`, without the product decomposition of the kernel. Let `F` be a nonarchimedean local
field, `K = inertiaFixedField F`, `𝒪 = fixedFieldIntegers F`, `H` an affine group over `K` with
building data `B` whose centralizer of the maximal split torus is a torus, and `x` a point of
the apartment. For depths `r ≤ s` in `ℝ≥0`, smooth models `M`, `M'` of `H` over `𝒪` with
`M(𝒪) = G(K)ᵐᶜ_{x,r}` and `M'(𝒪) = G(K)ᵐᶜ_{x,s}`, and every homomorphism of models
`ψ : M' → M` extending the identity of `H`, the scheme-theoretic kernel of the special-fibre
map of `ψ` is smooth, connected and unipotent.

`unramifiedMoyPrasadKernel_of_blocks` derives `UnramifiedMoyPrasadKernelStatement` from three
propositions taken as hypotheses:

- `MultipliableRootBlockModelStatement` (block models of multipliable roots with their
  congruence subgroups, module `MinimalCongruentFactorModels`),
- `MultipliableRootBlockKernelStatement` (special-fibre kernels between such block models,
  same module),
- `MinimalCongruentKernelImageStatement` (KP Proposition B.10.15, printed p. 693, for the
  minimal congruent models of a torus over `K`, module `TorusFiltration.KernelImage`).

`unramifiedMoyPrasadKernel` applies it to the proofs `multipliableRootBlockModel` (module
`MultipliableRootBlockModels`), `multipliableRootBlockKernel` (module
`MultipliableRootBlockKernels`) and `minimalCongruentKernelImage` (module
`TorusFiltration.KernelImageProof`).

## Implemented proof of `unramifiedMoyPrasadKernel_of_blocks`

If `r = s`, the two models have the same integral points and
`specialFibreKernel_properties_of_integralPoints_eq` (module `MinimalCongruentFactorKernels`)
applies. Let `r < s`, so `s > 0`.

*Cells.* As in `unramifiedMoyPrasadCongruence_of_multipliableBlocks`, the depth-zero cell
(`exists_minimalCongruentDepthZeroCell`), a generic cocharacter `ν` and injective enumerations
of the indivisible roots positive on `-ν` and on `ν` give, by
`TorusRootModelFamilyData.exists_minimalCongruentCell` applied at depth `r` to `M` and at depth
`s` to `M'`, factor models `N j` with homomorphisms `φ j : N j → M` and factor models `N' j`
with homomorphisms `φ' j : N' j → M'`. The factor models are smooth with geometrically
connected fibres, their integral points map onto the factor sets
`B.minimalCongruentFactorSet hT x r` and `B.minimalCongruentFactorSet hT x s` of their indices,
and the ordered multiplications `c` of the `φ j` and `c'` of the `φ' j` are open immersions
into `M` and `M'`. Since the factor sets decrease with the depth
(`minimalCongruentFactorSet_antitone`) and the generic factor maps are injective on rational
points (`TorusRootModelFamilyData.genericMap_injective`), smooth extension
(`IntegralModel.fixedField_hasSmoothHomExtension`) gives homomorphisms `f j : N' j → N j`
extending the identity; generic rigidity (`IntegralModel.hom_eq_of_generic`) gives
`φ' j ≫ ψ = f j ≫ φ j`.

*Factorization.* Let `h i` be rational points of `H` that are generic points of integral
points of the `N i` and whose ordered product lies in `M'(𝒪) = G(K)ᵐᶜ_{x,s}`. Since `s > 0`,
that product is also an ordered product of elements `p i` of the factor sets at depth `s`
(`minimalCongruentMoyPrasad_exists_orderedFactors`), which lie in those at depth `r`. Both
factorizations are ordered products of generic points of integral points of the `N i`;
integral points of `M` are determined by their generic points
(`IntegralModel.integralPointMap_injective`) and `c` is a monomorphism, so `h i = p i`, which
is the generic point of an integral point of `N' i`.

*The kernel lies in the cell.* By `IntegralModel.closedPoint_mem_range_orderedMultiplication`
(module `SpecialFibreKernelOrderedCell`), applied with the factorization property, every
integral point of `M'` whose image in `M` reduces to the identity has its closed point in the
range of `c'`. Hence the kernel inclusion factors through the special fibre of `c'`
(`IntegralModel.Hom.exists_specialFibreKernel_lift`, module
`SpecialFibreKernelOpenContainment`, using that `𝒪` is Henselian with algebraically closed
residue field and `M'` is smooth).

*Smoothness and connectedness.* `RelativeRoot.smooth_connected_orderedMultiplicationKernel_baseChange`
(module `KernelOrderedProductChart`) reduces them to the special-fibre kernels of the `f j`
being smooth, affine and connected, which is
`TorusRootModelFamilyData.minimalCongruentFactor_kernel_properties` (module
`MinimalCongruentFactorKernels`); this is where `MinimalCongruentKernelImageStatement` and
`MultipliableRootBlockKernelStatement` are used.

*Unipotence.* The kernel inclusion is a closed immersion into the special fibre of `M'`. That
special fibre is unipotent by `unramifiedMoyPrasadUnipotentFibre_of_multipliableBlocks` (module
`KPMoyPrasadUnramifiedUnipotentProof`) since `s > 0`, and `unipotentClosedSubgroup` (module
`UnipotentClosedSubgroupProof`) concludes.

## Relation to the source

KP prove Proposition 8.5.18 by referring to the proof of Proposition 8.4.15 (printed
pp. 306–307). There the kernel is shown to lie in the special fibre of the open cell, where it
is the product of the kernels of the maps between the factors, and each factor kernel is smooth
and connected. The implemented proof follows this for smoothness and connectedness; the factor
kernels are treated by KP Proposition B.10.15 for the torus, by KP Lemma C.5.3 for the roots
whose double is not a root, and by `MultipliableRootBlockKernelStatement` for the multipliable
roots. For the containment in the cell, the proof of Proposition 8.4.15 uses KP Corollary
8.4.12 and Proposition 7.3.12(5); the implemented proof uses instead that an integral point of
`M` reducing to the identity lies in the open cell of `M`, and the ordered factorization of
`G(K)ᵐᶜ_{x,s}`. Unipotence is obtained differently from the
proof of Proposition 8.4.15, which uses that the homomorphism has trivial kernel on every torus
of the special fibre: here the kernel is a closed subgroup of the special fibre of `M'`, which
is unipotent at positive depth (`UnramifiedMoyPrasadUnipotentFibreStatement`, KP Corollary
8.5.12(2)). The isomorphism of the kernel with the product of the factor kernels, which is part
of Proposition 8.5.18, is not stated.
