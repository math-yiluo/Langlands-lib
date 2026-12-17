# The product of a general linear group and a split torus of rank one

`blockReductive` proves that the group scheme
$\mathrm{GL}_n \times \mathbb G_m$ over any commutative ring is reductive.
The first factor is reductive by `GeneralLinear.isReductiveStatement`.
The second is a split torus by `isSplitTorus_gm`, so `IsSplitTorus.isReductive`
applies. `IsReductive.tensor` gives the result for the categorical product.

`blockImmersion` specializes this to $K[[t]]$ for a field $K$. It applies
`reductiveLinearClosedEmbedding` to the product, giving a closed immersion
of its affine Grassmannian into that of some $\mathrm{GL}_r$. The
closed immersion is understood on affine tests.

This supplies the second map in the construction of an immersion via a
character graph. The argument leaves the rank $r$ and the choice of linear
embedding to the reductive theorem. In particular it gives no formula
for $r$ in terms of $n$.
