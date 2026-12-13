# Integral coefficients for the level Hecke algebra

For a compact open level $K$ in a topological group and a commutative ring
$R$, `integralMap R K` sends the double-coset basis of the integral level
Hecke algebra to the same basis over $R$. In coordinates, it applies the
canonical homomorphism from the integers to $R$. This follows by checking
each coordinate on the integral basis, and gives injectivity in characteristic
zero.

The construction uses `heckeAlgebraBasis` and `heckeBasis_repr_heckeMul`
from `Langlands.Shimura.LevelHeckeBasis`. The latter computes each coordinate
of a product of two basis elements by a natural-number structure constant
independent of the coefficient ring. Thus the map preserves products of
basis elements. Two applications of linear map extensionality on a basis
extend the identity to all pairs. The double coset of the identity supplies
the unit in both algebras.
