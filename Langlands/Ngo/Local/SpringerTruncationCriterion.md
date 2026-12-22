# A criterion for truncation by centralizer translations

Write $K$ for the algebraically closed coefficient field of the disc and
$F=K((t))$. For a group scheme over the disc, `BoundedLoopSequence` asks
that each global function have a common bound on its pole orders along the
sequence of $F$-points. The bound can depend on the function.

For a centralizer family $s$, `HasBoundedTranslates` tests sequences of loops
$g_i$ such that $g_i^{-1}\gamma$ (using the given action at the reference
section) extends over the disc. It requires a strictly increasing sequence of
indices $\phi$ and centralizer loops $j_i$ such that
$s(j_i)g_{\phi(i)}$ is a bounded loop sequence. Here $s(j_i)$ denotes the
image at the reference section.

`SpringerTruncationCriterionStatement` takes a split pinned group in good
characteristic, a regular centralizer comparison and a generically regular
semisimple parameter on the geometric disc. Fix a lift of the Picard component
quotient modulo torsion and a presentation of the Springer fibre by finite
type stages. The bounded translate condition is equivalent to covering the
geometric points of the fibre by translations of one stage by the given lift.

This criterion is an auxiliary reduction of the truncation problem in Ngô
§3.4 to a valuation estimate. The equivalence itself does not assert the
estimate. The use of subsequences comes from testing a stage bound on sequences
of points escaping successively larger stages.
