# Weil weights of paired idempotent torus points

`pairedIdempotentHom` gives the homomorphism from the multiplicative group to the multiplier-one similitudes attached to an idempotent commuting with its image under the involution. It multiplies the idempotent unit at the parameter by the idempotent unit for its involution image at the inverse parameter.

In a finite-dimensional algebraic representation over the complex numbers, each eigenspace of an element of this torus admits a common eigenvector for the torus. Applying a linear functional that takes the common eigenvector to one expresses its character as a Laurent polynomial. Substituting \(T^{-1}\) into this polynomial gives a multiplicative inverse because the character takes inverse parameters to inverse values. A Laurent unit is a constant times a monomial and its value at one fixes the constant. Thus every eigenvalue is an integer power of the parameter. For a parameter of Weil weight zero the eigenvalues also have weight zero.

For any commuting family of operators with Weil eigenvalues of weight zero, `hasWeilEigenvalues_of_mem_closure` gives weight zero for eigenvalues of elements of the generated monoid. It chooses a simultaneous eigenvector in each eigenspace of the element under consideration. The eigenvalue on that vector is a product of weight-zero units.
