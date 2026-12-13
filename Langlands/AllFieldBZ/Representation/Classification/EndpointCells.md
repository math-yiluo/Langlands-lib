# Summing squared coefficients modulo the center

`memLp_two_of_strict` proves square summability for each smooth matrix coefficient of an admissible representation with unitary central character satisfying `Strict` in positive rank. It uses the covering and summation arguments of `ProductLeviTemperedSufficiencyProof` and `ProductLeviSquareIntegrableSufficiencyProof`.

The Cartan decomposition gives an antitone tuple for each group element. Subtracting its final coordinate changes the representative by a scalar, so `exists_cell` covers the central quotient by the images of cells indexed by fundamental multiplicities. `cartanCellCount` and left invariance bound the measure of each image by a fixed multiple of $\delta(\lambda)^{-1}$. The image of the integral subgroup has finite measure by compactness.

The unitary central character lets the coefficient norm descend to the quotient. Its measurability and the uniform cell estimate from `EndpointUpper` reduce the squared integral to a sum bounded by a constant times

$$\sum_{m\in\mathbb N^{n-1}}\prod_s (w_s^{2\varepsilon})^{m_s}.$$

Every ratio is less than one, so the geometric sums converge. When $n=1$ the index set of directions is empty and there is a single lattice point.
