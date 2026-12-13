# Strict ordinary exponents and square-integrable coefficients

The comparison follows Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, second edition (2000),
IV.2.5, pp. 79–80, and IV.3.2, p. 81. We expand the direct matrix
coefficient on the chamber of the opposite minimal parabolic. This choice
allows us to keep the module action in the second argument of the inner
product and to test ordinary coinvariants for the original parabolic.

For an admissible Hilbert realization with unitary compact action,
`exists_family` uses admissibility to obtain finiteness under the enveloping
center. Compact unitarity gives bifiniteness for smooth compact-finite
vectors. Together with continuity, these properties allow the given
chamber expansion theorem to be applied to every such pair.

`HilbertCoefficientFamily.dominated_by_splitCoinvariantExponent` takes an
exponent of one expansion and uses `exists_maximal_polynomial` to bound its
real part throughout the opposite closed chamber by that of a maximal
exponent $\mu$ in the family. For a suitable first vector the polynomial at
$\mu$ and compact arguments $(1,1)$ is nonzero as a map of the second
vector. Transport this map to the given module by the equivalence. A positive
root for the original pair is negative for the opposite pair, so the root
shift and maximality make the map vanish on the original nilradical images.
Since $\rho_{\mathrm{opp}}=-\rho$, the split action on the polynomials is
$\partial_H+(\mu+\rho)(H)$. Extracting a top-degree coefficient on the
finite-dimensional ordinary coinvariants gives the normalized character
$\mu$ by `mem_splitCoinvariantExponents_of_polynomial`.

`memLp_coefficient_of_chamber_bound` uses the sufficient condition
for square integrability, as in IV.1.7, p. 77. A chamber vector $H$ detected by a root is
nonzero. Strict positivity at $-H$ in the original chamber implies
$\operatorname{Re}\mu(H)<0$, so the dominated exponent also satisfies the
required strict inequality.

`memLp_coefficient_of_strict_exponents` derives this sufficient condition
from the full asymptotics hypothesis by specializing the integrability
criterion to $p=2$. The split component is trivial because the
zero group is the whole group, giving the unitary central transformation
law with character $1$.
