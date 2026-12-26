# Comparing measures in overlapping open charts

`MatchedMeasureCharts e μ ν x` is a local condition on a set equivalence
\(e:X\simeq Y\). Some open embedding \(a:U\to X\) contains \(x\) in
its image, \(e\circ a\) is also an open embedding, and every Borel
subset of \(U\) has images of equal mass in the two spaces. The parameter
space has its own topology. Its Borel sets suffice for the comparison.

## From charts to the whole space

If the condition holds at each point, `homeomorph` makes the original
equivalence into a homeomorphism. Indeed, preimages of open sets are
open in each source chart, and the same argument applied to images
proves openness. With Borel measures and a second countable target,
`measurePreserving` proves that \(e_*\mu=\nu\). On each target chart
the restrictions agree by pulling back the intersection of any Borel set
with the chart range. Second countability gives a countable subcover.
`Measure.ext_of_biUnion_eq_univ` then gives equality, including when the
cover has overlaps or when the spaces are empty.

## Charts from group projections

`of_projections` applies this criterion locally to two open orbits with
compatible quotient measures, for second countable locally compact
Hausdorff groups with closed stabilizers. Suppose open homomorphisms
from one such group \(C\) pull the two stabilizers back to the same
subgroup \(L\), their quotient maps correspond under \(e\), and both
satisfy `OpenProjection.SameKernel` for the same measures on \(C,L\).
Each projection has its own kernel. Ambient and stabilizer measures are
finite on compact sets and the stabilizer measures are right invariant.
The measure on \(L\) is right invariant, positive on open sets and finite
on compact sets. Closedness of \(L\) follows by taking a preimage.

Take \(U=L\backslash C\) and compose the two open quotient embeddings
of `QuotientKernelCancellation` with the orbit charts. These maps
correspond by the given identity on group elements. Choose one normalizing
function for \(L\) by `exists_continuous_isNormalizingFunction`. On any
Borel set both image masses equal the same integral over \(C\), by
`SameKernel.measure_chart`. This proves the local condition at the image
of the identity coset.
