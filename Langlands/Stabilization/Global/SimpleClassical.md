# Signed block charts at a simple classical coordinate

`Langlands.Stabilization.Global.SimpleClassicalStatement` specializes the
[rational criterion](SimpleRational.md) using the [signed block orbit
formulas](SimpleOrbit.md). It addresses the stabilizer argument in Arthur,
*The Endoscopic Classification of Representations*, §2.1, Corollary 2.1.2,
(2.1.11), pp. 61–62, and the unitary setting of Mok, *Endoscopic Classification
of Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5, §3.1,
Proposition 3.1.1(b), (3.1.9), p. 44. This is a derived sufficient condition
for the finite-place step of the simple projection.

Assume `SimpleOrbitStatement` and `SimpleRationalStatement`. Fix a local
family $Z$ over a nonarchimedean local field, an elliptic coordinate $e$
and a $p$-adic field $F$. Identify the rational points of the top base group
by a group isomorphism $i$ with the specified matrix group. The two fields
need not be definitionally equal. `SimpleClassical.Charts` assumes the
following conditions.

* The top base twist acts trivially on rational points, the top central
  character is trivial and a top symmetry of weight one induces the identity.
  Weights here and below are on paired regular lifts. The top and lower
  auxiliary projections preserve and reflect strong regularity. Every
  restriction is relevant.
* In repeated occurrences of a pair the images of the same base point
  under the Levi charts, read via $i$, are equivalent under the indicated
  block changes. Each pair symmetry has weight one and the images in the
  chart before and after that symmetry are likewise equivalent. Equivalence
  allows a finite sequence of changes and their reverses, including the
  empty sequence.

The conclusion is `Z.SimpleGeometry e` in each of the following cases.

* In split symplectic and odd special orthogonal groups `SplitStep` changes
  the general linear blocks by a signed block map and keeps the residual
  point after identifying the last cuts.
* For unitary groups over a quadratic extension of $F$ the assertion first
  produces simultaneous charts reading the prescribed blocks. `UnitaryStep`
  uses those charts and the field involution in the signed maps.
* In even special orthogonal groups of dimension $2m+2$, `EvenStep` uses
  block charts for flags without a wing or with last cut $m$, allowing
  either residual sign. It also allows wing charts with independent roots
  of the discriminant parameter and signed maps of the finished cuts.
  Here assume in addition `Reflection`, meaning a top symmetry of weight
  one intertwines the matrix coordinates by the reflection in the last
  axis.

The hypotheses concern the given local family. In particular this result
does not identify the chart changes of arbitrary transfer data.
