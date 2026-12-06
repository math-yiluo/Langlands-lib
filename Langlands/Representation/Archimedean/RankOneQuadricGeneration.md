# Finite generation for the raising operators of the rank-one quadric

The polynomial ring has the two families of coordinates \(x_i,y_i\).
They represent the vector and covector coordinates in the normalized
incidence relation \(\sum_i x_i y_i=1\). For the coordinate \(x_i\),
`raising` is
\(\partial_{y_i}+x_i(\alpha-E_x)\), where \(E_x\) counts the total
\(x\)-degree. The other family gives
\(\partial_{x_i}+y_i(\beta-E_y)\). These expressions come from
differentiating a vector and a covector normalized in their last
coordinates, with the two scalar parameters giving the contributions
from the normalizing coordinates.

`exists_finite_raising_generators` chooses a finite rectangular set of
monomials. If an exponent is outside this box, one applies the raising
operator to the monomial with that exponent decreased by one. The
coefficient of the desired monomial is the parameter minus the family
degree, which is nonzero beyond the cutoff. The differentiation term
has lower total degree. Induction therefore obtains the whole
polynomial ring from the box.

The raising operators preserve the ideal of the incidence relation.
If \(q=\sum_i x_i y_i-1\) and \(R_i\) is the raising operator attached
to a variable \(z_i\), then \(R_i(qp)=q(R_i(p)-z_i p)\).
`quadricRaising` is the action on the quotient.
`exists_finite_quadricRaising_generators` transfers the generation
argument to the classes of monomials in that quotient.
