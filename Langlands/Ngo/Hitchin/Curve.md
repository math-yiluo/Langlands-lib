# The curve and the twisting line bundle

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), fixes a smooth proper geometrically connected curve $X/k$ and a
line bundle $D$ with a chosen square root on p. 56. See also the use of
degree in §4.7 on p. 65 and the dimension computation in §4.13 on pp. 78–80.
The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

`Curve.genus X` is the dimension of $H^1(X,\mathcal O_X)$, `Curve.degree X D`
is $χ(D)-χ(\mathcal O_X)$ and `Curve.h X D i` is the dimension of $H^i(X,D)$.
These use the specified structure morphism `X.hom` to the spectrum of the
field. `Curve.SquareRoot X D` records a line bundle and an isomorphism from
its tensor square to $D$. It imposes no inequality on degree.

The module relates the slice and line bundle conventions to
`WeilConjectures.AlgebraicGeometry.Cohomology.EulerChar` and
`WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch`. It transfers local
trivializations by restriction to trivializations by pullback using the
canonical comparison for open immersions. For proper $X$ the field
extension lemmas for genus, degree and cohomology dimensions then give
`genus_extend`, `degree_extend` and `h_extend`. Here `extend X K` is the
pullback of the curve along the field extension and `extendBundle` uses
its projection to $X$.

On a smooth proper curve, degree is additive under tensor products of
line bundles. Applied to the given isomorphism this gives `degree_square`.
Geometric connectedness together with geometric reducedness from smoothness
identifies the constants with $k$. The line bundle results
`Scheme.Modules.finrankH_one_eq_zero_of_degree` and `Scheme.finrankH_zero_eq`
then yield $h^1(D)=0$ and $h^0(D)=\deg D+1-g$ when $\deg D>2g-2$.
`H_one_subsingleton` uses finite dimensionality to conclude vanishing of
the group itself. This calculation applies to the individual line bundle.
It does not compute the dimension of sections of the full twisted Chevalley
scheme.
