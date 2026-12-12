# Recovery of a fixed similitude orbit

`SimilitudeModel.matrixComponent` is the continuous matrix homomorphism in a coefficient factor. For a family of representatives of the form `s b * δ`, the recovery theorem uses a continuous norm map that converts twisted conjugation to ordinary conjugation. When `s b` commutes with the norm of the representative, its matrix and inverse are polynomials in the norm matrix on each component with a specified cyclic vector.

The coefficients come from `cyclicMatrixCoordinates`. Evaluating these polynomials at the norm of a varying twisted conjugate recovers the conjugates of `s b` and its inverse. The value and inverse matrices of the fixed twisted orbit follow by multiplication. This also proves equality of the stabilizers on the patch. The closed orbit embedding into the product of value and inverse matrices then gives integrability and local constancy for a fixed quotient measure by `integrable_locallyConstant_of_orbit_recovery`.
