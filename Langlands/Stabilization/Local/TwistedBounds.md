# Compact bounds in a common parameter space

`Twisted.TwistedBoundsStatement` is a parameter version of the exterior
comparison in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.4.4(4)–(5), pp. 976–977. It uses the compact
recursion of VIII.1.9, pp. 954–955 and the endoscopic link of VIII.3.9
and VIII.4.1, pp. 968–972.

The first hypothesis asks for four properties of the regular hull integral
in [TwistedArthur](TwistedArthur.md). They are the equality of the two
Arthur weights, integrability, linearity in the test and vanishing outside
a compact set of Levi labels. Both label spaces lie in universe zero.
The comparisons with `Geometry.raw` under `ArthurData.HeightMatch` in
`TwistedArthurStatement` are unnecessary here. The remaining hypotheses
are `TwistedLiftStatement`, `TwistedLinksStatement` and the following data
for the link expansions on source charts.

* `AmbientChart` identifies the Levi in each intermediate source and
  supplies the data of the [regular hull integral](TwistedArthur.md).
  The ambient label factors through the Levi label by a map pulling
  compact sets back to compact sets. `BoundData.weighted` identifies the
  uncorrected rows with those integrals on the common regular locus.
* The Levi transfers have [compatible parameters](TwistedLift.md).
  On each stable geometric subspace the corresponding individual form
  comes from the ambient central parameters by `AmbientTransfers.individual`.
  `StableRowSupport` assumes the compact support estimate for the stable
  rows before this sum. Support of a distribution is tested downstairs
  through the projection of the auxiliary group.

For each input the ordinary compact row at every level vanishes outside
a compact set of Levi labels. The compact endoscopic form vanishes on
all geometric distributions over any finite set of labels disjoint
from a fixed compact set depending on the test. In particular the top
compact terms vanish simultaneously at common regular points outside a
compact set. Pulling back this bound to the patching coordinates gives
the exterior identity for the endoscopic minus invariant defect with
comparison class `ordinaryTheta - endoscopicTheta`, in the order fixed
by the [difference of the links](WeightedDifference.md).

This bound concerns parameter images. It makes no assertion that the
inverse image of a compact parameter set in the group is compact modulo
conjugation.
