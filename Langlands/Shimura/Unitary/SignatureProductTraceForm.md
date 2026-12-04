# The real trace form on a product of signature centralizers

The bilinear form on the real algebra of a finite product of complex matrix
algebras is the sum of the real parts of the matrix traces of products.
`productMatrixTraceForm_units_conj` proves its invariance under simultaneous
conjugation by units. In each factor, multiplying two conjugates gives the
conjugate of their product, and cyclicity of the matrix trace removes the
conjugating unit.

`productMatrixTraceForm_nondegenerate_skewCommutant` restricts the form to
the skew-adjoint part of the commutant of a semisimple similitude. Testing
against a skew-adjoint matrix supported at a single factor reduces
nondegeneracy to the trace form on that factor's skew-adjoint commutant.
This is the matrix form used in defining the Haar density of the Harris
real centralizers in `HarrisKottwitzRealTests`.
