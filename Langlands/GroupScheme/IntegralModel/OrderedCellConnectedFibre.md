# Connected special fibres through an ordered open cell

Module `Langlands.GroupScheme.IntegralModel.OrderedCellConnectedFibre`,
namespace `Langlands.GroupScheme.IntegralModel`.
All declarations are at an arbitrary universe `u`.

## Setting

`R` is a local domain with fraction field `K`, `M` an integral model over `R` of a group `G`
over `K`, with special fibre `M_s` over the residue field `κ` of `R` and reduction map
`M.reduction : M(R) → M_s(κ)`. For a finite family of factor models `N i` of groups `A i`
with homomorphisms `incl i : A i → G`, model homomorphisms `φ i : N i → M` over `incl i` have
an ordered multiplication `∏ N i → M` (`RelativeRoot.orderedMultiplication`).

## Statements

- `exists_reduction_lift_of_closedPoint_mem`: if `j : P → M` is a morphism over `Spec R` whose
  underlying morphism is an open immersion and the closed point of an integral section `x` of
  `M` lies in the range of `j`, then the reduction of `x` factors through the special fibre of
  `j`, i.e. the base change of `j` along `Spec κ → Spec R`.
- `geometricallyConnected_finiteProduct`: if every `N i` is smooth with geometrically connected
  fibres, the structure morphism of the finite product of the groups of the `N i` is
  geometrically connected.
- `connectedSpace_specialFibre_of_orderedCell`: let `R` be Henselian with algebraically closed
  residue field, `M` smooth, every `N i` smooth with geometrically connected fibres, and the
  ordered multiplication of the `φ i` an open immersion. If the generic point of every integral
  point of `M` is the ordered product of the images under the `incl i` of generic points of
  integral points of the `N i`, then the special fibre of `M` is connected.

## Implemented proof

For the lift, `exists_section_lift_of_closedPoint_mem` (module `SpecialFibreKernelOrderedCell`)
factors `x` through `j`; base-changing that factorization to `Spec κ` and comparing both
pullback components with `reduction_left` gives the factorization of the reduction.

The product statement applies `smooth_geometricallyConnected_pi` (module
`KernelProductChartGeometry`) to the family reindexed by `ULift (Fin n)` and transports along
`finiteProductUniverseIso`, geometric connectedness being invariant under isomorphism.

For the main statement, the special fibre of the product is connected by geometric
connectedness, and the special fibre of the ordered multiplication is an open immersion
(`specialFibre_pullback_map_isOpenImmersion`). Every rational point of `M_s` is the reduction
of an integral point `g` (`reduction_surjective`). By hypothesis and
`integralPointMap_injective`, `g` is the ordered product of integral points of the factors,
so its closed point lies in the range of the cell and its reduction factors through the special
fibre of the cell. Since `M_s` is locally of finite type over the algebraically closed field
`κ`, `connectedSpace_of_isOpenImmersion_of_forall_rationalPoint` (module
`OpenImmersionRationalPoints`) shows that `M_s` is connected.
