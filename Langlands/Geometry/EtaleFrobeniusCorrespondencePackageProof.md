# Comparison for the Frobenius correspondence

`frobeniusCorrespondencePackage` proves `FrobeniusCorrespondencePackageStatement`
with its four universe parameters. The comparison data are an input of
this statement.

The algebraic closure has the characteristic of the finite field, so the
prime and invertibility hypotheses pass to it. Properness of the geometric
base follows by pulling back the proper model. Finiteness of the first leg
is part of the geometric torsor hypothesis.

Use the realization of the system pulled back along the model projection,
with the supplied Frobenius coefficient and correspondence coefficient.
`packageGlobalComparison` gives the equivalence of fixed points, the
comparison on each cohomology group, and a bound together with the
alternating trace equality. For the same system and coefficient maps,
`packageLocalComparison` gives the equality with the λ-adic local trace
at every contracting open lift. The two comparisons thus give all four
clauses for the same correspondence.
