# Integration of parameter-dependent polynomial exponentials

`PolynomialExponentialParameterIntegralStatement` fixes a finite set \(S\) of
complex-valued real-linear exponents on a finite-dimensional real vector
space \(V\). For each integration variable \(y\), suppose \(f_y\) has a
polynomial-exponential representation with exponents in \(S\) and with sum
of degree bounds plus one per summand at most \(d\). The displacement \(b_y\)
can vary with \(y\). If \(y\mapsto f_y(x+b_y)\) is integrable for every
\(x\in V\), then \(x\mapsto\int f_y(x+b_y)\,d\mu(y)\) has a representation
with exponents in \(S\) and total bound \(|S|(d+1)\).

Translation shifts the polynomial of each summand and multiplies it by the
constant \(e^{\lambda(b_y)}\). These operations preserve its degree bound.
Each translated function therefore lies in the sum of the spaces
\(e^\lambda\operatorname{Pol}_{\le d}(V)\) indexed by \(S\).
These spaces are finite-dimensional, so their sum contains the pointwise
integral by `Langlands.Archimedean.InductionStages.integral_mem`. Writing the
result with one degree-bounded polynomial per label gives the total bound.
The proof uses integrability of the translated values directly.

This is a finite-dimensional step for the compact-coordinate integral in
the proof of right equivariance of regularized periods. In Zydor's proof,
the displacement in the truncation coefficient depends on an Iwasawa compact
coordinate. A finite set of allowed exponents for the nonconstant terms
continues to exclude zero after integration if it excludes zero at every
compact coordinate. [M. Zydor, *Periods of automorphic forms over reductive subgroups*, Theorem 4.1(4), p. 33](https://arxiv.org/pdf/1903.01697v2#page=33)
