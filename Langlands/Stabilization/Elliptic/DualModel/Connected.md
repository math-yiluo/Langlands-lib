# Connectedness of matrix images of complex points

For an affine group scheme $G$ over $\mathbb C$ and a matrix representation
$\rho:G\to\mathrm{GL}_N$, this module studies the map $\rho$ on complex points
(`MatrixRepresentation.rationalMatrix`).

- `continuous_rationalMatrix`: this map is continuous for the classical topology
  `rationalPointTopology ℂ G.X` on $G(\mathbb C)$. It is the composite of the continuous point
  map of $\rho$ (`continuous_rationalPointMap`) with the homeomorphism between the complex
  points of $\mathrm{GL}_N$ and the invertible matrices
  (`rationalPointsAffineHomeomorph`, `GeneralLinear.affinePointsHomeomorph`).
- `isConnected_range_rationalMatrix`: if $G$ is smooth, of finite type and connected, then
  the image $\rho(G(\mathbb C))\subseteq\mathrm{GL}_N(\mathbb C)$ is connected. The
  complex points of a smooth connected complex scheme form a connected space
  (`Cohomology.ArtinComparison.connectedSpace_complexPoints_of_smooth`). The continuous image
  of a connected space is connected.
