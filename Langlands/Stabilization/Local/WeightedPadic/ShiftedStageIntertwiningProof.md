# Comparison of replacement fractions on translated outer tori

`shiftedStageIntertwining` proves
[ShiftedStageIntertwiningStatement](ShiftedStageIntertwining.md) assuming
[ProjectedDenominatorStatement](ProjectedDenominator.md).

## Compactness after projection

Fix an outer chamber and use descent geometry to extend it. Use the two
standard pairs of the weight blocks, including their measures and
parametrizations of fixed spaces. For either direction,
[stageRadicalQuotient](StageRadicalQuotientProof.md) gives a homeomorphism
from the outer radical quotient to the refined one.
`StageDirection.project_qHeight` identifies the projected height after
this homeomorphism with the outer height, for the same compact element.
Thus the refined fiber of the projected height is the continuous image
of the outer height fiber. The latter is compact by
[intertwiningHeightFiber](IntertwiningHeightFiberProof.md). This proves
`projected_compact` in both directions.

Apply the hypothesis on projected denominators to each refined integral,
retaining its measure and block coordinates. This gives the asserted open
dense domains along every translate. At a regular composite twist the
original fractions have nonzero denominators. When the new denominators
are also nonzero, `StandardChart.agree` identifies each pair of evaluations
by uniqueness of continuation, giving the asserted formulas for the two
operators of the composite block.

## Comparison along the translate

As in [stageIntertwining](StageIntertwiningProof.md), the map on the
extended chamber is the equivalence induced by inner evaluation on fixed
sections. Use [StageDirection.compare_of_den_ne](StageDirection.md) in
each direction with the replacement fraction. This supplies the two
nonzero scalars independently of all parameters. For the displaced outer
parameter \(s+C.\mathrm{shift}(\ell)\), the composite parameter is
\[
 z=\nu+p(s)+G.A.\mathrm{shift}(\operatorname{extendParam}(\ell)).
\]
The phase identity for the displacement follows from the compatibility
of the two real height realizations. Multiplying by the phase of \(p(s)\)
contributes the outer phase of the projected height at \(s\), by duality.
The comparison therefore applies when the displaced outer parameter is
regular and the refined denominators are nonzero at \(z\).

Finally, in an identity \(jA=cDi\) with \(A,i,j\) invertible and
\(c\ne 0\), injectivity and surjectivity of \(D\) follow by transport
through the equivalences and cancellation of \(c\). Finite dimensionality
gives a continuous inverse. Applying this argument twice proves
invertibility of both refined evaluations without any regularity
hypothesis on the composite twist.
