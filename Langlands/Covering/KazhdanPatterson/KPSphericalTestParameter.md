# Parameters from a family of spherical tests

For an admissible representation with a fixed line, take a family of compact-open
corner tests $f_i$ indexed by $0\le i\le r+1$. Suppose the corner character has
value one at $f_0$ and nonzero value at $f_{r+1}$. `kpSphericalTestParameter`
is the unordered tuple of $r+1$ nonzero complex numbers whose standard Hecke
scalars for the specified $p$-adic field are these values.

`existsUnique_kpStandardScalars` adapts the interpolation argument of
`Langlands.Representation.Unramified.SphericalHeckeSpectrumExistenceProof`
to arbitrary scalar data $c_i$ with the two endpoint conditions. With $q$ the
residue cardinality, take the polynomial with coefficient
$c_i/((-1)^i\sqrt q^{\,i(r+1-i)})$ in degree $i$. Its constant coefficient is
one and its degree is $r+1$. The Euler polynomial existence theorem realizes
it by an unordered tuple with multiplicities. Uniqueness follows from
`eq_of_standardHeckeScalar_eq`.

Suppose now that the representation is unitarizable and the Haar measure is
invariant under inversion. Pair the integrated action of a test with a nonzero
fixed vector, using the invariant positive form. Cauchy–Schwarz bounds the
absolute value of the matrix coefficient by the squared length of that vector.
Dividing by this length squared bounds the character by the integral of the
absolute value of the test. The adjoint formula for the integrated action
identifies the character of the conjugate inverse test with the complex conjugate
of the character. `kpSphericalTestParameter_letters` gives the resulting bound
and both scalar actions needed for products of tests in the discrete trace.

This construction uses unitarizability on the group where the tests act. It
does not identify the reconstructed tuple with the parameter of a character lift.
