# Nonemptiness of the smooth generically regular cameral locus

`Langlands.Ngo.Hitchin.smoothCameralNonempty` proves
`Langlands.Ngo.Hitchin.SmoothCameralNonemptyStatement`. The source for the
existence assertion is Ngô Bảo Châu, *Le lemme fondamental pour les algèbres
de Lie*, Publ. Math. IHÉS **111** (2010), §4.7, pp. 64–66, Proposition 4.7.1
and Lemma 4.7.3. The proof works directly with the smooth locus of the
universal cameral projection.

Let $X$ be a smooth proper geometrically connected curve over an
algebraically closed field $k$, and let $D$ have degree greater than
$2g(X)$. The split root datum is reduced and satisfies `GoodCharacteristic`
for the chosen base. The twisted toral data include the finite group torsor
and compatible dilation. The proof uses the given positive weighted
presentation `HasSplitPresentation` of the twisted base bundle and the
isomorphism representing its sections by a locally Noetherian scheme $B$.

First, `toralTwistCover` gives finiteness of the cover with the outer twist.
`twistedMap_finite` preserves it through twisting by $D$. Polynomiality of
the split invariant ring gives smoothness of the split toral base.
`exists_generic_regular_parameter` uses evaluation at one rational point to
prove smoothness of $B$ and to find a generic point $t$ in the open of
generically regular sections.

It remains to show that the universal projection is smooth everywhere over
$t$. `Wall.generic_smooth` in `CameralChartEvaluation` reduces this assertion
to a split chart, with the following ingredients.

* `CameralWallTangent` shows that at general rational points on each root
  hyperplane one tangent direction supplements the quotient differential.
* `CameralIncidenceTangent` lifts tangent vectors by combining a variation
  of the parameter with motion along the curve. Interpolation supplies the
  required variation along the curve. `CameralWallDensity` uses geometric
  irreducibility of fixed-value evaluation fibers to prove density of smooth
  points above each wall.
* `CameralSplitSmooth` uses étaleness away from the walls. On a wall a bad
  point over a generic parameter would have a strict generization smooth on
  the wall, then a further strict generization off the wall. `WallDensity`
  rules out this chain by the dimension bound on the finite cover of a
  relative curve. `SplitCameralDescent` transfers the conclusion from the
  charts to the universal projection.

This gives the same scheme point $t$ in both opens. The point supplied by
the proof may be nonclosed.
