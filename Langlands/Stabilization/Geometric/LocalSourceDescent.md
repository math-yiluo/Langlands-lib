# Weighted descent on the regular rows of a smaller Levi

This is the descent step of James Arthur, *A stable trace formula III.
Proof of the main theorems*, §3, pp. 34 and 38–39. For a source Levi
\(M\) of the ambient group, a smaller Levi \(R\) supplies tests of
cuspidality by induction from regular points of \(R\) that are also
regular in \(M\).

The records use `InducedDiagram` for the inclusions, the split component
spaces and the relation of the intermediate triplets to the ambient
triplet. The strict increase from the split component of \(M\) to that of
\(R\) is part of the diagram. `DescentLaws` fixes the measured constant
terms. The weighted descent formulas themselves are inputs on the
induced regular arguments.

* `OrdinaryDescent` takes the invariant and endoscopic descents with the
  same splitting coefficients `D.d` and lower comparison systems selected
  at the nonzero coefficients. `OrdinaryDescent.vanish` identifies the
  ordinary ambient row by `SourceLevi.eval`. The smaller regular row
  is geometric by `sourceStabilityLaws`. `InducedDiagram.induced_defect`
  cancels the two sums term by term using earlier comparison.
* `PrincipalDescent` takes the stable descent with coefficients `D.e`
  computed from the split component and centre data. Its selection
  condition concerns the lower stability systems.
  `PrincipalDescent.vanish` first uses `stable_induction` to identify the
  induced row. `stable_row_independent` compares the two transversals of
  the same stable class on the fixed measured space using
  `StableLocalization.same_sum`. Thus the row is stable geometric for
  each lower system. `InducedDiagram.principal_vanishes` then gives zero
  on every unstable ambient test.

Both vanishing results accept `LocalInductionHypotheses`, including the
strictly larger Levi cases in the same triplet. The descent arguments
use earlier triplets, since the nonzero splitting coefficients force
strict enlargement of the ambient split component. Comparison or
stability at the initial pair is left open.
