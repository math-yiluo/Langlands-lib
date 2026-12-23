# Weight projections preserve the Lie lattice of a model with a split integral torus

Let `A` be a domain with fraction field `L`, `H` an affine group of finite type over `L` and
`N : IntegralModel A L H` an integral model whose group scheme is smooth over `A`. Its Lie
lattice `N.lieLattice` is the image of `Lie(N)` in the generic Lie algebra `GenericLie A H`,
identified with `Lie(H)` by `GenericLie.equiv A H`.

## Statement

- `IntegralModel.projection_weightSpace_mem_lieLattice`: let `i` be a homomorphism from the
  coordinate split torus `𝔾_m^I` over `A` to the group of `N`, let `j : T ⟶ H` be a split torus
  of `H`, and let `e : T ≅ 𝔾_m^I` be an isomorphism over `L` such that the generic fibre of `i`
  (`N.genericSplitTorusHom i`) equals `e⁻¹ ≫ j`. Then for every character `χ` of `T` the
  projection of `Lie(H)` onto the weight space of `χ` for `j`, along the sum of the other weight
  spaces (the weight decomposition `isInternal_weightSpace_of_isSplitTorus`), maps `N.lieLattice`
  into itself.

## Proof

An element of the lattice is `N.lieMap X` for `X ∈ Lie(N)`. The adjoint action of `𝔾_m^I`
on `Lie(N)` through `i` decomposes `X` as the finite sum of its universal adjoint coefficients
`X_m`, `m ∈ ℤ^I` (`splitTorus.universalAdjointCoefficients_sum`), and `X_m` lies in the weight
space of the exponent character `m` (`universalAdjointCoefficients_mem_exponentWeightSpace`).
By `lieMap_mem_weightSpace_genericSplitTorusHom`, the image `N.lieMap X_m` lies in the weight
space of the generic fibre `e⁻¹ ≫ j` for `m`, which by `weightSpace_comapIso` is the weight
space of `j` for the character `χ_m` of `T` obtained from `m` through `e`. Hence the projection
onto the weight space of `χ` sends `N.lieMap X_m` to itself if `χ_m = χ`
(`InternalSum.projection_of_mem`) and to `0` otherwise (`InternalSum.projection_of_mem_ne`).
The projection of `N.lieMap X` is therefore a sum of terms `N.lieMap X_m`, which lies in the
lattice.
