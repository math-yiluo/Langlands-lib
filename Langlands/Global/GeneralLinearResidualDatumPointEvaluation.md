# Evaluating the initial Levi average at finitely many points

`DatumGramContour.pointIntertwiner` evaluates the adelic intertwining operator
of one Weyl term on the given datum section at a point of the group. The
parameter is `datumBlockParameter` applied to a tuple of complex numbers,
one per source block.

`exists_initialPlaneCoefficient_sum` applies to a nonempty block list,
a cuspidal datum section with split-centre-trivial inducing realizations,
and compact additive adele quotient. For each fixed Weyl index there are
finitely many adelic points and complex weights such that
\[
 C.\mathrm{initialPlaneCoefficient}(\varphi,u,i,v)
 =\sum_j c_j\,C.\mathrm{pointIntertwiner}(\varphi,i,p_j,s(u,v)).
\]
Here \(s(u,v)\) is the singleton chart parameter. One choice works for
all centred real tuples \(u\) whose ordered gaps exceed a fixed threshold
and all imaginary coordinates \(v\). The weights absorb the Gram scale and
the conjugate test section.

This is a finite-dimensional consequence of
`MainTermFamily.intertwiningSquareIntegrableExpansion`.
`exists_gap_regularAt` places these planes in its region of validity.
Restrict each fixed output form to the product of the compact group and
the norm-one Levi quotient and multiply by the conjugate restriction of
the test form. The two restrictions are square integrable, so each product
is integrable. The expansion puts the full integrand in their finite span.

In `exists_integral_eq_finite_evaluation` evaluation at points separates
this span of actual functions. By `exists_sum_eq_of_separating`, the
integral as a linear functional on the span is a finite combination of
those evaluations. Fubini identifies the integral with the iterated Levi
and compact integrals. Mapping the selected representatives through the
Levi embedding and multiplying by the compact coordinate gives the stated
adelic points. The argument uses no point evaluation on classes modulo
almost-everywhere equality.
