# Regular parameters on integral models

`RationalLie.regularModelTower` equips `modelTower` with a toral chart
for a regular parameter \(b\) and a distinguished node. The point \(X\)
of the chart lies in the orbit specified by \(b\), and \(e\) identifies
the character lattice in the root datum with the geometric characters
of the common centralizer torus \(T\).

`RationalLie.HasToralRepresentative X e x` requires a map from \(T\)
to the ambient group which becomes a closed subgroup embedding over
the separable closure. Over that field there must be a tangent vector
\(\xi\) of \(T\) with
\[
  X(\chi) = d(e\chi)(\xi)
\]
for every character in the chart, and a geometric conjugator carrying
the extension of \(x\) to the image of \(\xi\). The embedding here
can differ from the rational stabilizer embedding of \(x\). This
allows the same toral presentation to witness support for several
rational classes.

`RationalLie.RegularModelTowerStatement` relates the model data to
two conditions used in `RegularLieComparison`.

* Assuming `ToralIntegralStatement` and a toral representative for
  every class at every node, a rational conjugate in the Lie lattice
  forces integrality of \(b\). This is `RegularLieTower.Supported`.
* For any family of measures, `RegularLieTower.ReductionMeasures`
  is equivalent to the volume test `ModelNode.Normalized` at every
  node. The latter uses the given stabilizer embeddings. This part
  has no hypothesis on toral representatives or integrality.

These are consequences of the geometric support criterion for the Lie
unit and the reduction normalization in `ModelTower`. They do not
supply the chart, class representatives or comparisons of ordinary
weighted integrals.
