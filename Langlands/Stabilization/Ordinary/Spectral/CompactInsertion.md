# Reproducing coefficients through a finite-dimensional space

This is auxiliary representation theory for the ordinary level character
in the spectral comparison of Arthur, *A stable trace formula I*, §3,
pp. 38–39 and §6, pp. 88–89. To separate one coordinate of a matrix
coefficient from the rest, one can insert a compact average between the
two actions.

Let \(K\) be a compact Hausdorff group with Borel Haar measure and let
\(\rho\) act by continuous linear operators on a complex Banach space
\(H\), with continuous orbits. Assume `IsAdmissibleGKModule` for its
underlying representation. For a representative weight \(a\),
`finite_image` places all vectors
\[
 A_a b=\int_K a(k)\rho(k)b\,dk
\]
in one finite-dimensional subspace. Indeed, for fixed \(b\), `average`
intertwines left translation of the weight with \(\rho\). Restrict to
the finite span of translates of \(a\), which has continuous matrix
coefficients. Admissibility gives finite dimension of the space of
intertwiners out of this span. Evaluation at \(a\) gives the required
subspace.

With Haar measure inner regular on sets of finite measure, `insert`
starts with a finite-dimensional space \(W\) of functions on \(K\).
Density of representative weights and `CompactReproduction.reproduce`
give a weight that integrates every continuous member of \(W\) to its
value at the identity. The same finite-dimensional subspace works for
all \(b\), and for each \(b\) the vector \(z=A_a b\) satisfies
\(\ell(z)=\ell(b)\) simultaneously for every continuous linear functional
whose coefficient \(k\mapsto\ell(\rho(k)b)\) lies in \(W\). The proof
passes the functional through the Bochner integral.
