# Equivariance and coordinates of the polynomial differential

`Langlands.Ngo.toralDifferential_spec` proves `ToralDifferentialStatement`.
The argument applies to the entire character module. It needs no
characteristic hypothesis and no choice of positive roots.

The first projection of `toralFirstOrder` agrees with the identity on
integral characters, so `toralAlgHom_ext` makes it the identity. Taking the
second projection gives the sum rule and, by multiplication in the trivial
square-zero extension, the product rule
$$d(fh)=f\,dh+h\,df.$$
The differential kills constants and sends each linear generator $v$ to
$1\otimes v$.

The diagonal action satisfies $g(f\omega)=(gf)(g\omega)$ by tensor
induction. Thus equivariance of $d$ on constants and linear generators
extends to every element by induction on the symmetric algebra. In
particular, each invariant generator has invariant differential.

For the coordinate identity, pull a polynomial back by the inverse of
`toralCoordinates`. The differential of the pullback of a variable is the
corresponding basis vector of the twice extended lattice basis. Induction
on multivariate polynomials now compares each coordinate of the differential
with the partial derivative. The constant and addition cases use the rules
above. For multiplication by a variable, both product rules give the same
terms since the basis coordinate and the partial derivative of the variable
are the same Kronecker delta. Applying this identity to the chosen
polynomial generators gives the gradient rows in the stated order.
