# Extracting the archimedean subspace

`kpDiscreteArchimedeanFactor` proves `KPDiscreteArchimedeanFactorStatement` by applying `kpRestrictedFactor` on the closed summand $X$. The argument uses the given admissible isotypic models and their bound on fixed dimensions. It does not derive these local hypotheses from genuineness.

## Separation of the actions

`RestrictedProductCocycleData.continuous_restrictIn` expresses restriction to any set of places as `RestrictedProduct.mapAlong` for the identity on indices, with identity or constant-one maps on the coordinates. Each preserves the distinguished subgroup. The projection to the finite part followed by the cover map therefore acts strongly continuously by `continuous_kpL2RightAction_orbit`.

The pure archimedean subgroup commutes with the image of that projection by `kpCommute_archimedean_finite` and `coverMap_restrictIn_compl_mem_kpFiniteAdelicCover`. For positive rank, `finite_projection_kpSelectedArchimedeanGridRight` puts the complementary image in the pure archimedean subgroup. Surjectivity of the cover map and the product identity for complementary restrictions show that a subspace invariant under both actions is invariant under the entire cover. Joint irreducibility follows by `restrictAction_irreducible`.

## Local compressions and the finite level

`restrictIn_single` identifies each finite coordinate action with the original local embedding. To pass the isotypic density hypothesis to maps into $X$, restrict their codomains. The image in the ambient space of the closed span in $X$ is closed because $X$ is closed, and contains all the original intertwining images. Thus it contains $X$. Now `kpIsotypicHeckeBound` shows finite dimensionality at arbitrarily small compact open subgroups and scalarity at the distinguished subgroups outside the exceptional set and the places where openness fails. At archimedean coordinates the finite action is trivial, so even the trivial subgroup gives a Hecke algebra contained in the scalar algebra.

`kpRestrictedFactor` now gives the required subspace and compression identity. Include the archimedean places in its finite exceptional set. Then every level family away from that enlarged set agrees with its own finite restriction, proving the asserted invariance under the original cover map.
