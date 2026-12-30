# Integral sections in pinned matrix coordinates

The construction of `OriginMatrices.exists_paired_origin` refines the
construction in `FacetOriginLiftsProof`. The common Chevalley representation
is kept fixed throughout. It supplies two additional properties of the
resulting origin model.

* `OriginMatrices.LiftsPoints` applies to arbitrary generic and special points
  whose pinned matrices come from one invertible matrix over the integers.
  Pull the special point back along the residue comparison. Its matrix is
  the reduction of the integral matrix, by injectivity of the identification
  of residue fields. The generic point has the required matrix by
  `genericPoint_matrix`. The local immersion lifting theorem applied to
  these two points gives an integral coefficient point. Passing to sections
  restores the generic conjugation and gives the prescribed reduction.
* `Chart.OriginModel.ReadsTorus` detects integrality on the full character
  lattice. Each diagonal entry in the pinned torus matrix of a section is
  integral by naturality of the representation. The inverse section gives
  the same conclusion for the inverse torus point. Characters taking
  integral values at both points form a subgroup containing all weights
  of the representation. Those weights generate the lattice.

For the underlying origin model, the torus lift follows by applying the
general point lift to `originTorusMatrices`. The tangent form of local
immersion lifting applies to common matrices on the toral and root parts.
`rootMatrixPropagation` produces the latter from the common coroot and
simple root matrices. Finally `Chart.OriginLifts.originModel` uses the
separable lattice stabilizer theorem to identify the integral points.
