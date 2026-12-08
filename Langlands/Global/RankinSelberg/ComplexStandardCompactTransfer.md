# Weighted compact transfer for the complex standard module

Let \(e\) and \(f\) intertwine the compact action and real Lie derivatives
from the compact-finite complex standard module into the smooth carriers
of two jointly continuous Banach representations. Let \(F\) carry a
finite-dimensional matrix representation of \(U(n)\) to continuous
functions with the left translation action. For any weight \(F(a)\),
group element \(g\), and compact-finite vector \(v\), the theorem gives
one compact-finite vector \(z\). Its two underlying evaluations are the
weighted Haar integrals of the translates of the underlying evaluations
of \(v\) by \(kg\).

The proof combines the two maps into the smooth carrier of the product
representation. The compact and derivative identities on the product
follow componentwise. The closed underlying range of the product map is
group invariant by `ComplexStandardOrbitClosure`. The average belongs to
that closed range because it integrates vectors in the closed submodule.

The integrand weight comes from a finite translation type, so
`CompactWeightedOrbit` gives a compact-finite average. The algebraic
product image is an admissible quotient of the compact-finite standard
module, using `PrincipalSeriesAdmissible` and `GKModuleQuotient`.
`AdmissibleCompactFiniteClosure` therefore puts the average in the
algebraic image. Haar measure is transported by the equivalence between
unitary matrices and compact units, and the two projections give the
claimed identities on the matrix unitary group.
