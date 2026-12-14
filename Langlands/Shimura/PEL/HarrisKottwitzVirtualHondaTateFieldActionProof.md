# Field action via the regular representation

`virtualFiniteFieldAction` proves `VirtualFiniteFieldActionStatement`.
The equation of minimal polynomials makes polynomial evaluation at $x$
factor through the quotient defining $\mathbb Q(g)$. Compose the regular
representation of $M$ in a basis over $\mathbb Q(g)$ with entrywise
application of this homomorphism. The resulting matrices send $g$ to
the scalar matrix with entry $x$.

Take the power with one copy per basis element, using
`virtualPowerCoordinates` for both prime-local and rational endomorphisms.
Transport the diagonal unit with entry $u$ back to this power. Conversion
from prime-local to rational morphisms commutes with the projections and
inclusions. Naturality of finite-field Frobenius for the inclusions then
identifies the twisted Frobenius matrix entry by entry. Transport the
matrix action back along the rational coordinates. The degree is positive,
so the matrix algebra is nontrivial and the action of the field is faithful.
