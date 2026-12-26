# Smaller groups under a central extension

This is a derived compatibility of the induction hypothesis on p. 15
of Arthur, *A stable trace formula II*, with the change of group in §2,
pp. 18–22. In particular an extension of the quasi-split inner form can
have a different center. One must explain how its comparison is obtained
from the permitted case on the original quasi-split inner form.

`HasTraceSystem` requires the analytic inputs of Levi transport and a
distinguished pair at the given solution. The root extraction lemma and
`InvariantLeviTransportStatement` give the invariant identity at the
root. `reflect_extended` uses a nonempty transfer row and reflection for
the ordinary basis to reflect admissibility on the extended basis.

`HasTraceSystem.ascend` transports the full comparison upwards for a
quasi-split lower group. Equality on ordinary labels follows from the
recursion. For an extended label outside the stable subset, pull back
the label by the basis equivalence and use (2.4). If the result is
outside the extended elliptic domain its residual coefficient vanishes
by support. Otherwise the lower comparison applies since stability of
a basis element is preserved in both directions.

`QuasiSplitLift` requires a concrete presentation over a case in the
original family satisfying the quasi-split exception. It includes the
central extension, basis and transfer data, a solved system and its
trace system. `InductionHypothesis.extension` uses this presentation
only for the exceptional branch. For strictly smaller groups, equality
of derived dimensions along the extension and surjectivity on components
give the original strict inequality. Equality of dimensions, inclusion
of the smaller cases and availability of the presentations are hypotheses.
