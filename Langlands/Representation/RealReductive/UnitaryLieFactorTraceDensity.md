# Trace density of product Haar measures

`unitaryLieFactorLinearEquiv` evaluates a skew-adjoint element of the product
matrix algebra in each signature component. The componentwise exponential
identity follows because evaluation is a continuous algebra homomorphism.
`hasTraceDensity_unitaryLie_iff` identifies the preimage of a matrix
exponential box with the corresponding image under the Lie group exponential.

For `hasTraceDensity_unitaryLieFactorProductMeasure`, choose a basis in each
factor and form their disjoint union basis. The exponential box in this basis
has product preimage under assembly of the signature factors. Its Haar mass
and coordinate volume both factor. The trace Gram matrix is block diagonal
in the same basis, so the determinant is the product of the factor
determinants. Taking the finite product of the limits gives the product of
the trace scales. Existence of a trace density for Haar measure and
nondegeneracy of the trace form identify that scale from this one basis.
