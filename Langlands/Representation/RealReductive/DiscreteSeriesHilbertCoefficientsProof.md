# Proof of the Hilbert-space coefficient test

Haar measure on a linear real reductive group is right invariant. On the
image of the group in the ambient unit group, its adjoint action preserves
the trace form \((X,Y)\mapsto \operatorname{tr}(L_{XY})\) by trace cyclicity.
Positivity of the involution gives nondegeneracy by testing \(X\) against
its involute. `IsExpLieAlgebra.isMulRightInvariant_of_adjointPreserves`
applies to the image, and the continuous group isomorphism transfers right
invariance back to \(G\). Inversion preserves this Haar measure.

When the norm-one subgroup is all of \(G\), the two Borel structures make
its inclusion a measurable embedding that pushes the pulled-back measure
forward to the original measure. It therefore identifies square integrability
of the coefficients on the two groups.
Irreducibility gives a nonzero Hilbert space, and density of the
\(K\)-finite vectors gives a nonzero \(K\)-finite vector \(x\).
`memLp_two_coefficients_of_one` uses the square-integrable coefficient
\(\langle x,\pi(g)x\rangle\) to obtain square integrability of all
Hilbert-space coefficients. The converse follows by taking \(K\)-finite
vectors in the Hilbert-space coefficient test.

The \(K\)-finite test is the one in Knapp (1986), Theorem 8.51, printed
p. 258, and Wallach (1988), §1.8.2, printed p. 39.
