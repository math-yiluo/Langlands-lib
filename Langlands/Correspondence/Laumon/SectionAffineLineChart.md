# An affine-line function cutting out a section

Let \(V\to B\) be smooth of relative dimension one with a closed section, and
let \(B\) be smooth over \(k\). At any point of the section there is an affine
open in \(V\) and a smooth map from it to the affine line over \(k\) whose
scheme-theoretic zero fibre is the restricted section. The map is étale when
\(B\) is étale over \(k\).

The proof uses the étale chart along a section from
`WeilConjectures.AlgebraicGeometry.SectionEtaleChart`. The pullback of the
standard coordinate generates the restricted ideal of the section. Composition
with the projection from the affine line over the base to the affine line
over the field gives the required smooth map. On the chart, equality of the
pulled-back coordinate ideal and the ideal of the section proves the cartesian
zero-fibre identity.
