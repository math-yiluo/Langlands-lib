# The common geometric correspondence of a real K-space

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.8, p. 12, define corresponding rational pairs by matching
geometric semisimple classes with strongly regular source. In I.1.11,
pp. 16–17, the endoscopic space is common to the components, and the
set of pairs for the K-space is the disjoint union of the component sets.

`KNormStatement` expresses the geometric step in these definitions. It
assumes a real `KSpace`, a component $i$, a real affine group scheme $H$
with automorphism $θ$, and `NormData` for that component and target. It
does not construct the target or the initial norm chart from a dual datum.

* `geomPoint` applies the frame to a rational point of the union and
  views the result as a point of the base-changed group in component $i$.
  `NormMatches` tests the chart on that point and the base change of $δ$.
* For fixed $δ$, every nonempty matching fibre is one geometric conjugacy
  class in the union. Matching is invariant under `KSpace.Stable`.
  These assertions concern the matching relation before regularity cuts.
* There are charts on all components obtained by transporting the source
  along its shifted geometric comparison. They have the same descended
  determinant, the same relative strong locus and the same matching test
  on the union. Each component's `NormData.Related` is the restriction
  to rational points in that component.
* `ChartPairs` and `KSpace.NormPairs` impose semisimplicity on the target
  and strong regularity on the source, which includes source semisimplicity
  through `RegularModel`. The equivalence from the dependent sum inserts
  the component index on the source and keeps the target point unchanged.

The fibre assertion is motivated by geometric norm uniqueness and
conjugation invariance. The comparison uses the frame composition law
and transport of a geometric norm chart under a change of source origin.
