# Polynomial growth of monic factor coefficients

Specialize the coefficients of a monic polynomial \(P\) in
\(\mathbf C[x_1,\dots,x_n][T]\) at a complex tuple \(x\).
`exists_monicFactor_coeff_growth` gives a bound
\(A\max(1,\lVert x\rVert)^d\) for the norm of every coefficient of
every monic factor in a monic factorization of \(P_x\).

The Mignotte estimate bounds each coefficient of the factor by a
binomial coefficient times its Mahler measure. The complementary
monic factor has Mahler measure at least one, so the measure of the
factor is at most that of \(P_x\). The latter is bounded by the sum
of the norms of the specialized coefficients of \(P\).
Expanding each multivariate coefficient into monomials gives the
growth bound with the maximum of their total degrees.

`max_norm_complexAffineLine_le` transfers this bound to a complex
affine line by the triangle inequality.
