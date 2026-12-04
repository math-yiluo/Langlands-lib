# Algebraic factors defined by clopen sets of simple roots

Let \(P\) be a polynomial in one variable whose coefficients are complex
polynomials in \(n\) parameters, and \(g\) a complex polynomial in the
parameters. `ComplexRootLocus P g` is the space of pairs \((x,t)\) in
\(\mathbf C^n \times \mathbf C\) with \(g(x) \ne 0\) and \(P_x(t) = 0\),
where \(P_x\) is the specialization at \(x\), with the subspace topology.
For a set \(C\) of such pairs, `clopenRootFactor P g C x` is the monic
product of the factors \(T - t\) over the elements \(t\) of
`complexRootFinset P_x` with \((x,t) \in C\). When \(P_x \ne 0\) these are
the distinct roots \(t\) of \(P_x\) with \((x,t) \in C\). When \(P_x = 0\)
the root finset is empty (Mathlib's convention for the roots of the zero
polynomial), so the product is \(1\), even if some pairs \((x,t)\) lie in
\(C\). Monic \(P\), as in the results below, has nonzero
specializations. By `clopenRootFactor_mul_compl`, when \(P\) is monic,
\(g(x) \ne 0\) and \(P_x\) is separable, this product times the product
for the complement of \(C\) is \(P_x\).

`exists_polynomial_clopenRootFactor` assumes that \(P\) is monic, that
\(P_x\) is separable wherever \(g(x) \ne 0\), that this locus is nonempty,
and that \(C\) is clopen. It gives a polynomial \(Q\) over the parameter
polynomials with \(Q_x\) equal to the selected product at every \(x\)
with \(g(x) \ne 0\).

Near a parameter tuple, take the holomorphic branches through its roots
(`exists_localComplexRootBranches`). A branch through a root in \(C\)
stays in \(C\) near the tuple, and a branch through a root outside \(C\)
stays outside. So the coefficients of the selected product are
holomorphic on \(g \ne 0\). The monic factorization with the complementary
product and `exists_monicFactor_coeff_growth` give one polynomial growth
bound for these coefficients. Along every complex line,
`exists_mvPolynomial_of_line_holomorphy_and_growth` turns each
coefficient into a polynomial in the parameters, and these coefficient
polynomials assemble into \(Q\).

This construction is derived. It is the analytic step in the proof that a
connected smooth complex scheme has connected complex points, which Milne
uses for the degree-zero case of the comparison theorem: J. S. Milne,
*Étale Cohomology* (1980), III §3, discussion of the case \(i = 0\) of
Theorem 3.12 before Lemma 3.14, printed p. 118 (PDF p. 132).
