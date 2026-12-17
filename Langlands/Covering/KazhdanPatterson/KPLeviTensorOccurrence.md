# A local metaplectic tensor product from a block map

`HasUnitaryLocalModel` records an irreducible admissible model whose
intertwiners into a unitary representation span the specified subspace
densely. The action on the ambient inner product space preserves the
inner product.

`HasEquivariantBlockMap.metaplecticTensor` concerns a local covered Levi
with a given comparison to the block cocycle. Suppose there is a nonzero
continuous multilinear block map as in `KPLeviLocalTensor`, equivariant
for the determinant-power block product. If genuine smooth models for
the blocks have dense images and a genuine smooth model for the Levi
satisfies `HasUnitaryLocalModel`, the latter is a genuine metaplectic
tensor product of the former for some character of the ambient centre.

For the central character, apply `Renard.Smooth.centralCharacter` to the
copy of the ambient centre inside the covered Levi. The Levi is closed
in the local cover and inherits local compactness and sigma compactness.
For the intertwiner, apply `HasEquivariantBlockMap.localize` with the
surjection `blockCoverPowerProjection`. The group on the receiving end
is open in the covered Levi, so restriction preserves admissibility.
`coveredLeviBlockPowerTensor_apply` identifies the action on pure tensors.
The resulting nonzero intertwiner is a morphism of the smooth
representations required by `IsGenuineMetaplecticTensorProduct`.
