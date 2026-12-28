# The passage from regular support to geometric support

`NonstandardWeightedGermStatement` formalizes the two support reductions
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, VII.9.2, pp. 924–925. For fixed stable towers with forms
\(s_1,s_2\), a test transfer with transpose \(T^*\), and a fixed
coefficient \(c\), assume

\[
 s_1(\delta_i)=c\,s_2(T^*\delta_i)
\]

on the matching regular orbital generators in a set \(U\). The conclusion
is the same equality on the sum of geometric distribution spaces over a
set \(Z\) of semisimple invariants. `classFilter p z` uses the map \(p\)
from regular indices to their invariants. Neither \(Z\) nor \(U\) needs
to be open. Their role as the two sufficiently small regions of VII.9.2
is expressed by the support condition below.

* `Shifts` specifies orbital translations by split centre points on
  each side, with the two integral maps out of a common torus of
  `NonstandardLogarithms`. The common roots have small coordinates and
  the residue characteristic exceeds five.
* `Neighborhood.moves` asks that in general position near one, the first
  translation act continuously on invariants and carry the given class
  to the first support of a `ClassPair` of `NonstandardEquisingular`.
  Its nearby matching generators must belong to \(U\). The neighborhood
  of one may depend on the original class.
* `Deformation` requires the matching coefficients to transform with
  the representative factors and trivial common multiplier. It also
  requires the auxiliary data of `WeightedShift` on each local geometric
  distribution and its image. These include the descent identities and
  estimates in general position for the ordinary forms. The first
  matching locus must be dense and first orbital evaluations continuous.

This reduction leaves the regular identity and verification of these
geometric conditions for particular nonstandard pairs as inputs.
