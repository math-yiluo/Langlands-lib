# Cohomology detected by the product test at infinity

The Harris real unitary matrix model is defined for all \(n \in \mathbb{N}\).
For \(n \geq 1\) the distinguished factor is \(U(n-1,1)\) with maximal
compact subgroup \(K_1=U(n-1)\times U(1)\). It is noncompact for \(n \geq 2\).
At \(n=0\) the matrix groups are trivial. The complementary group \(K_c\)
is the product of the compact factors.

Let \(\sigma\) be a continuous unitary Hilbert representation. Given an
irreducible coefficient type \(M\) of \(K_c\) and a nonzero equivariant map
from \(M^\vee\) to the ambient compact-finite vectors,
`harrisCoefficientImageEquiv` identifies \(M^\vee\) with the image \(F\).
Conjugating through this equivalence identifies the character of \(M^\vee\)
with the trace of the matrix type \(\tau\) on \(F\). The entries of \(\tau\)
are continuous Hilbert matrix coefficients and \(\tau\) is unitary.
Consequently \(\overline{\operatorname{tr}\tau(c)}=\operatorname{tr}M(c)\).
With an inversion-invariant Haar probability measure on \(K_c\),
`harrisCoefficientImageProjection_apply` identifies the \(\tau\)-isotypic
projection \(P\) with \(\dim F\) times the average against
\(\operatorname{tr}M(c)\).

Write \(Y\) for the operator of a continuous, compactly supported
\(K_1\)-bi-finite test on the distinguished factor and \(Z\) for \(Y\)
composed with the compact character average. Suppose that \(Z\) is trace
class with nonzero trace and \(M\) has continuous matrix coefficients.
A vector on which \(Z\) is nonzero provides the required equivariant map
by `exists_harrisCoefficientHom_of_characterIntegral`. Now \(YP=(\dim F)Z\).
The trace transfer to the multiplicity representation gives a trace class
test operator whose trace multiplied by \(\dim F\) is
\(\operatorname{tr}(YP)\). Homogeneity of the trace and \(\dim F>0\) give
equality with \(\operatorname{tr}(Z)\) after cancelling the dimension.

For topologically irreducible \(\sigma\) whose compact-finite vectors admit
a differentiating, compatible Lie action, the final theorem applies the
Euler–Poincaré trace identity of the distinguished test pair. Its coefficient
is the multiplicity of \(M\) in the ambient coefficient system \(W\). The
theorem gives nonzero relative cohomology with coefficients \(V\otimes W\),
where \(V\) is the space of compact-finite vectors of \(\sigma\), in some
degree \(i\leq 2(n-1)\). It takes the nonzero trace of \(Z\) and the real
test-pair identity as hypotheses.

This is the cohomological implication used in Clozel, *Représentations
galoisiennes associées aux représentations automorphes autoduales de GL(n)*
(1991), proof of Proposition 4.11(ii), pp. 129–130. The proof uses
`compactAverage_isotypicWeight`, `exists_integral_trace_multiplicityAction`,
and `exists_nontrivial_harrisUnitaryTensorCohomology_of_multiplicityTrace`.
