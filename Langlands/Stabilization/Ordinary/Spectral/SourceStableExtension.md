# Pullback of stable rows along a geometric tensor

In the stable case of Arthur, *A stable trace formula III. Proof of the
main theorems*, §5, proof of Corollary 5.2, pp. 71–73, extension by a
spherical factor has to respect the restriction to unstable tests. This
module gives a sufficient finite linear combination property for use in
`LevelElimination`. The argument works for any fixed added test satisfying
the tensor identity.

`Model.geometricCase` packages the tests and distribution basis at the
initial discrete level $L$ with supplied coefficient families. Given a
geometric enlargement $Y$ at the places of a refined level $M$, `enlarged`
uses its test space and distribution basis at $M$, assuming the geometric
images of the discrete tests lie in this space. `IsTensorExtension` says
that on every test at $L$ the discrete enlargement has geometric image
obtained by tensoring with the same test $g$ in the added variables.

`IsTensorExtension.extendsRows` assumes `RegularProducts` for $Y$ and
regular normalization at the enlarged level. It proves `ExtendsRows` by
working with linear forms on the original discrete tests. In the finite
sum over orbits of a regular stable class, `RegularProducts.off_range`
kills the orbits outside the image of the pairing. Pull the others back
along this injection, then group them by the added orbit $k$. For each
nonempty fibre, `RegularProducts.original` identifies the old orbits
with the orbit set of an old regular stable class. The factorization law
supplies a common scalar on this fibre, independent of the original test.
Thus the contribution of the fibre is a scalar multiple of the old stable
row. Summing gives membership in the algebraic span, even if several
added orbits contribute. This argument needs no converse assertion about
recovering the stable rows from their common kernel.
