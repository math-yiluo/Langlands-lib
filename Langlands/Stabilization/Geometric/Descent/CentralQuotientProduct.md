# The global quotient by an induced central torus

For the central quotient in Arthur, *A stable trace formula II. Global
descent formulas*, §1, pp. 11–13, `QuotientFrame.global W` constructs a
global K-group from a global K-group $H$ and an induced central torus $W$
with its localization data. `globalExtension W` gives the projection from
$H$ with global kernel $W$. This construction also applies to the torus
inherited by a global descendant.

At every finite place the subgroup `integral` is the image of the
specified compact open subgroup of the original component. The local
projection is continuous by functoriality of the rational point topology
and surjective by induced torus descent. Its source and target are locally
compact Hausdorff groups. Second countability gives sigma compactness of
the source, so the open mapping theorem makes the projection open. Thus
the image subgroup is compact and open.

The localization square gives `atPlace_map` by functoriality on adelic
points. To prove `restricted`, lift a quotient adelic point to an adelic
point of the original component by `CentralQuotient.adelic_surjective`.
Its coordinates are integral at almost all finite places, so their images
are as well. Conversely, choose preimages of the given tuple, choosing a
preimage in the specified subgroup whenever one exists at a finite place.
The lifted tuple satisfies the original restriction and therefore comes
from an adelic point. Its projection realizes the given tuple.

The quotient retains the component index maps. The original bijection
between global indices and tuples of local indices reindexes the adelic
base changes of the quotient components to give `product`. The comparison
with each such model uses the identity isomorphism and injectivity of the
coordinate map on affine group points. The same localization square gives
compatibility of the global and local extensions.
