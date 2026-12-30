# Variation in the coordinates of the local Lie family

Let $F$ be a local field of characteristic zero, $K$ an algebraic closure
and $C$ an ordinary context with identity twist and trivial twisting
cochain. Suppose the pinned dual groups and the realization of the
pointed datum are given. Let $R$ consist of the two full Levi models and
local families of `RowModels`. For an endoscopic toral point $Y$ with
regular ambient coordinates, let $y$ belong to its stable toral class and
let $c$ be the parameter represented by its transported ambient coordinates.
Write $z$ for the ambient family base at the image of $c$. If $x$ is in
the ambient toral class and its rational orbit contains the family point
indexed by $i$, `RowModels.variation` proves under `OrdinaryGeometry` that

$$
  \Delta(y,x) = R.\mathrm{data}.\mathrm{character}(c,i)\,\Delta(y,z).
$$

This is a derived identity. The proof keeps track of the direction of the
class character and compares the two choices of algebraic closure.

* `OrdinaryToralChart.exists_fixed` aligns the prescribed ambient chart
  with an endoscopic chart. The adjusted dual point has a fixed realization
  on the resulting target by `IsAdjustedPoint.existsUnique_realizesDual`.
  The commuting square of torus isomorphisms and surjectivity on
  cocharacters give its value in the pinned ambient coordinates.
* `OrdinaryGeometry.variation_tower` picks a rational representative over
  $K$ using `FullLevi.representatives_point`. Its endpoint and the given
  endpoint over a second separable closure above $K$ belong to the same
  rational orbit. `variation_at_chart` and `classWeight_tower` transport
  the inverse character evaluation, assuming agreement on the extended
  pinned cocharacters. Every cocharacter occurs in this test because the
  chart map is an isomorphism.
* In `RowModels.variation` the second closure is the separable closure
  used by the local family. `CoordinateModel.toralChart` keeps the same
  rational centralizer. Its `cocharacters_eq` identity converts the
  required compatibility into the evaluation property of the pointed
  data. The full Levi inclusion is the identity, so its class points are
  precisely the transporter endpoints and its base is the family vector.

`RowModels.Normalized` asks for $\Delta(y,z)=1$ at the indicated base
for every row and compatible regular parameter satisfying `IsRowFibre`.
`classParameters_of_normalized` combines that hypothesis with the variation
identity to obtain `OrdinaryClassParameters`. The absolute base value
remains a hypothesis of this implication.
