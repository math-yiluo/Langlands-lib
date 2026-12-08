# A homogeneous polynomial positive on transverse covectors

For a finite-dimensional real Lie algebra with central radical, the form in
`ReductiveInvariantForm` identifies a covector $\xi$ with the unique vector
$x$ satisfying $\xi=B(x,-)$. `adjointTransverseCovectorPolynomial` expresses
the pullback of `adjointFixedSpacePolynomial` under this identification, with
inputs in the dual basis. Each variable is replaced by the corresponding
degree-one coordinate polynomial of the inverse identification. Evaluating the
substitution consequently gives the original polynomial at $x$. To prove
homogeneity, Lean expands the original polynomial as a sum over its support.
Each monomial becomes a product of the linear coordinates to the corresponding
powers, so its degree of homogeneity is preserved.

If $e$ is a Lie automorphism fixing the center pointwise, invariance of $B$
identifies $\xi\circ e$ with $e^{-1}x$. Invariance of
`adjointFixedSpacePolynomial` under $e^{-1}$ then gives invariance on covectors.

If $\xi$ annihilates $\operatorname{im}(e-1)$, the corresponding $x$ is fixed
by $e$. When the fixed space is abelian and complements
$\operatorname{im}(e-1)$, `eval_adjointFixedSpacePolynomial_pos` applies.
The inverse identification sends a nonzero covector to a nonzero vector, so
the pulled-back polynomial is strictly positive on such covectors.
