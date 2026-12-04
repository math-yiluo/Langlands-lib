# Connectedness of an irreducible monic complex root locus

Let \(P\) be a monic irreducible polynomial in one variable over
\(\mathbf C[x_1,\dots,x_n]\) and \(g\) a complex polynomial in the
parameters. Assume that \(g(x) \ne 0\) for some \(x\), and that the
specialization \(P_x\) is separable wherever \(g(x) \ne 0\).

`connectedSpace_complexRootLocus` proves that the root locus
`ComplexRootLocus P g` of pairs \((x,t)\) with \(g(x) \ne 0\) and
\(P_x(t) = 0\) is connected. Given a clopen subset and its complement,
`exists_polynomial_clopenRootFactor` algebraizes the products of the
selected roots and of the complementary roots as two polynomials over
the parameter ring. Their product agrees with \(P\) after specialization
on the nonempty open set \(g \ne 0\), so it equals \(P\). A nonempty side
supplies a root of its factor at some specialization, so that factor
has positive degree and is not a unit. Irreducibility of \(P\) therefore
forces one side to be empty.

`connectedSpace_complexMonicHypersurface` proves under the same
hypotheses that the whole root locus \(\{(x,t) \mid P_x(t) = 0\}\) is
connected. Its projection to the parameters is open
(`isOpenMap_monicPolynomialRootProjection`), and the locus \(g \ne 0\) is
dense (`dense_polynomialNonvanishing`). So the part of the root locus
over \(g \ne 0\) is a dense connected subset, and its closure is the
whole locus.
