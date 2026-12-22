# The induced representation is a closed embedding

This module shows that the image of the induced representation `rep D φ` of `Induced` is a
connected Zariski closed subgroup of $\mathrm{GL}_N(\mathbb C)$.

- `mono_bigRep`: the induced representation is a monomorphism of group schemes. On points
  its matrix is block diagonal, and the block at $q=1$ is the Chevalley embedding
  composed with an isomorphism, which is a monomorphism.
- `isClosedSubgroup_bigRep`: a monomorphism from a smooth connected affine group into
  $\mathrm{GL}_N$ over a field is a closed immersion (`HomImage.isClosedSubgroup_of_mono`).
- `rep_range_eq` identifies the image on complex points with the range of the affine point
  map at $\mathbb C$ (`rationalMatrix_baseAffineTestIso`).
- `isPolynomiallyDefined_rep_range`: the image of a closed immersion is cut out by
  polynomials in entries and inverse entries
  (`MatrixRepresentation.affineMatrix_range_isPolynomiallyDefined`).
- `rep_range_algebraic` combines this with `mem_of_forall_entryPolynomial` of `Zariski`:
  the image is the zero set of the entry polynomials vanishing on it.
- `isConnected_rep_range` applies `isConnected_range_rationalMatrix` of `Connected` to the
  smooth connected Chevalley group.
