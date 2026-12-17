# The character on a stabilized coordinate line

Let $i\colon H\to G$ be a homomorphism of group schemes over a commutative
ring, and $\rho$ a matrix representation of $G$. Suppose on every scheme
test that points in the image of $i$ preserve the $j$th coordinate vector
up to a unit. `exists_lineCharacter` produces a homomorphism
$\chi\colon H\to\mathbb G_m$ whose value at every test point $y$ of $H$
satisfies
$$\rho(i(y))e_j = \chi(y)e_j.$$

Restricting $\rho$ along $i$ turns the image hypothesis into
`MatrixRepresentation.PreservesCoordinateLine`. The construction
`coordinateLineCharacter` in `Chevalley.UnipotentLine` applies to this
restricted representation over an arbitrary base ring. In that construction
the scalar is the $j$th diagonal entry, so it is compatible with pullback,
and the action on the coordinate vector makes it multiplicative.
`coordinateLineCharacter_scalar` identifies the value of the character
with the scalar in `coordinateLineScalar_spec`, giving the displayed
equality for the original representation. This provides the character
for a graph construction without any unipotence assumption on $H$.
