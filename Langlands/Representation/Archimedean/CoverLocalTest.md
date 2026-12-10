# Local cutoffs with mixed Lie derivatives on a finite central cover

`RealReductiveGroup.coverLocalTest` pulls a complex-valued function on the ambient
real algebra back along the covering projection and the linear group embedding.
It restricts that function to a set in the cover and extends it by zero.
`tsupport_coverLocalTest_subset` bounds the topological support by any closed set
containing the part of the pulled-back support inside the defining set.
`continuous_coverLocalTest` gives continuity when the defining set is open and
contains that closed set.

`coverLocalTest_mem_schwartz` applies to an ambient smooth function when this
closed set is compact and the Borel measure is finite on compact sets. For each
word in the two Lie algebra actions, the proof recursively evaluates an ambient
Fréchet derivative in the direction \(u\mapsto -Xu\) or \(u\mapsto uX\). These
directions are the initial velocities of the projected left and right
exponential curves, as computed by `hasDerivAt_project_coverOrbitCurve` for
`coverOrbitCurve`. The recursion preserves smoothness and does not enlarge
topological support. The resulting derivatives extend by zero, and near each
point the derivative identity follows from the chain rule inside the defining set
or from local vanishing outside the closed support bound. Continuity of the
algebraic scale and compact support give the required weighted integrability.

Bernstein and Krötz use a smooth test with small support to approximate the
identity in the proof of Lemma 12.6 of *Smooth Fréchet Globalizations of
Harish-Chandra Modules*, §12.1.5. The local cutoff construction gives the
mixed derivative and weighted integrability facts for tests obtained from
ambient smooth functions on a finite central cover.
