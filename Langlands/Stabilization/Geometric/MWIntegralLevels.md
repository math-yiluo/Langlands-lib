# Integral coordinates for hyperspecial families

Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VI.1.1, p. 592
(`moeglin-waldspurger-2016-twisted-stabilization-2`), require the
hyperspecial groups and spaces to be the integral ones at almost all
places. They explain that this condition is independent of the model
away from finitely many places. They also note that a rational point
belongs to the chosen spaces almost everywhere.

`Langlands.Stabilization.MWIntegralLevelsStatement` gives an affine
coordinate version for use in the ordinary specialization of VI.5.2(1)
and VI.5.5, pp. 694 and 697. Fix a number field \(F\), a finite set
\(V\) of places and an `Input` \(A\) at \(V\). Write \(G\) for the
underlying group of its triplet. `IntegralCoordinates` specifies finitely
many generators of \(F[G]\) as an \(F\)-algebra. Its `points` at \(v\)
are the points on the completed group at which each generator has value
in \(\mathcal O_v\). `HeightTransfer.project` identifies the completed
group points with the affine points over \(F_v\).

`A.IntegralLevels` means that a single such family of generators
describes `A.levelSet` in this way for almost all finite \(v\) outside
\(V\). This is a hypothesis on each individual family. For example, in
an affine presentation over a ring of \(S\)-integers, use the generic
fibres of generators of the model algebra. A given \(F_v\)-point off
\(S\) extends to an integral point precisely when evaluation on these
generators lands in \(\mathcal O_v\), since then evaluation maps the
entire model algebra into \(\mathcal O_v\). The statement takes the
coordinate descriptions as input and makes no construction of models.

The two conclusions are as follows.

* Each adelic point of \(G\), hence in particular each diagonal rational
  point, belongs locally to `A.levelSet` at almost every finite place
  outside \(V\), in the coordinates given by `Input.coord`.
* If \(B\) is a second input at \(V\) on the same triplet with
  `B.IntegralLevels`, some finite set \(E\) satisfies `A.AgreeOutside B E`.
  The levels agree at every finite place outside \(V\cup E\), with
  heterogeneous equality allowing the local point types to depend on
  the triplet. The generators may differ between the two families.

The second conclusion supplies the `integral` premise of
`System.OrdinaryUnitInputs` when every inner entry has integral levels.
`RelatedLevels` includes equality of the triplets. The other premises
of the hyperspecial comparison remain separate. The coordinate argument
uses `AdelicGroupPoints.eventually_generatorIntegralPoints_subset` from
`Langlands.Global.AdelicRestrictedProductTest` to compare two choices of
generators uniformly in the local point.
