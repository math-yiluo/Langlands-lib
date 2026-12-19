# Polynomial coordinates on the unipotent radical and linear coordinates on its Lie algebra

This module supplies, in the setting of `UnipotentPushforwardStatement`
(`Langlands.Endoscopy.Weighted.UnipotentPushforward`), the coordinate systems on
`U(F) = U_G(λ)(F)` and on its Lie algebra `𝔲 = unipotentLie M χ` used for the change of
variables `u ↦ Ad(u⁻¹) Z − Z`, and proves that the integral structures match. All
declarations are in the namespace `Langlands.Endoscopy.Weighted.UnipotentPushforward`.
The topologies are those of the target module: the canonical topology on rational points
(`unipotentPointTop`) and the module topology on `RationalLie.Space` (`lieSpaceTop`).

## Linear algebra

- `continuous_linearMap_submodule`: let `K` be a topological field, `V` and `W` vector
  spaces over `K` with their module topologies, and `p` a subspace of `V` with the subspace
  topology. Every linear map `p →ₗ[K] W` is continuous. It extends to a linear map on `V`
  (`LinearMap.exists_extend`), which is continuous for the module topology
  (`IsModuleTopology.continuous_of_linearMap`).
- `continuousEquivOfSubmodule p e` upgrades a linear equivalence `e : Kⁿ ≃ₗ[K] p` to a
  continuous linear equivalence: `Kⁿ` carries its module topology (`IsModuleTopology.instPi`),
  and the inverse is continuous by `continuous_linearMap_submodule`.
  `continuousEquivOfSubmodule_apply` states that it agrees with `e`.

## Finite type

`locallyOfFiniteType_of_isConnectedReductive`: a connected reductive group over a field is
locally of finite type, since it is smooth (`IsConnectedReductive.smooth`).

## Coordinates

Let `F` be a nonarchimedean local field, `G` an affine group over `F`,
`M : IntegralModel 𝒪[F] F G` with `M.group` smooth over `𝒪[F]`, `χ` a cocharacter of
`M.group` whose generic dynamic unipotent subgroup is affine, and
`y : Fin n → DynamicUnipotent.coordAlgebra M χ` polynomial coordinates of the integral
model of `U` (`hy : Function.Bijective (MvPolynomial.aeval y)`; such `y` exist by
`DynamicUnipotent.exists_coordinates`, with homogeneous `y j` of positive weights).

- `lieCoordinates M χ hy : (Fin n → F) ≃L[F] unipotentLie M χ` is
  `continuousEquivOfSubmodule` applied to `DynamicUnipotent.unipotentLieEquiv M χ hy`: the
  vector with coordinates `v` is the image under the differential of `U ⟶ G` of the Lie
  algebra element whose `y`-coordinates have infinitesimal parts `v`.
  `lieCoordinates_apply_coe` records this.
- `subgroupCoordinates_preimage_eq_lieCoordinates_preimage`:

  ```text
  subgroupCoordinates M χ hy ⁻¹' {t | ↑t ∈ M.integralPoints}
    = lieCoordinates M χ hy ⁻¹' {N | ↑N ∈ RationalLie.lattice M}.
  ```

  Both sides are the set of `v` with all coordinates in `𝒪[F]`
  (`DynamicUnipotent.subgroupCoordinates_preimage_integralPoints` and
  `DynamicUnipotent.unipotentLieEquiv_mem_lieLattice_iff`). This equality is what compares
  the normalization of the Haar measure on `U(F)` by `U(F) ∩ M(𝒪)` with that of the Haar
  measure on `𝔲` by the Lie lattice, through the coordinates.

The smoothness of `M.group` holds when `G` and the special fibre of `M` are connected
reductive (`IntegralModel.isSmooth_of_reductive_localField`).

## Provenance

These are internal constructions of the Library for the change of variables of
Waldspurger (2009), §4.4, p. 146. The Lean statements are not quoted from that source.
