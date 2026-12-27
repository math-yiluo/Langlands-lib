# Recovering a packet from the identity parabolic

This is a deduction from the [mixed test comparisons](GeneralStep.md)
and the [identity parabolic model](WholeIsolation.md) for the local
relations of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets*, arXiv:2410.13504v3, §§1.6 and 1.10.
It applies at any key of a fixed table, including keys admitting proper
presentations.

## Choosing the comparison function

Write $a$ for the Arthur representative. For a full component
representative $s$, `Presentation.wholeWord` has identity Weyl element
and residual representative $s+a$. Its component after the Arthur shift
is exactly $s$, since $2a=0$. Define

$$
 V(s,f)=R.\mathrm{value}(\mathrm{whole},\mathrm{wholeWord}(s),f).
$$

`OperatorTests` is `MixedTests` with this particular reference function.
The hypotheses still include the principal and ordered comparisons, operator
descent and lists, matching sums for intertwining traces, and the conditions
for even orthogonal groups.

Suppose `MixedTests` holds with any function $F$. On supported tests,
apply the ordered comparison to a matching sum realizing the intertwining
trace of `wholeWord`. This gives $F(s,f)=V(s,f)$. It suffices for both
the principal comparison, whose connected tests have the required support
at zero, and the ordered comparison. For the opposite component in the
even case, vanishing for $V$ follows from the intertwining trace condition
because the determinant of $a$ is zero. Hence `MixedTests.operatorTests`
replaces $F$ by $V$ without assuming any linearity of $F$ or claiming
equality on arbitrary tests.

## Evaluating the trace

`WholeModel.value` assumes the equivalences, identity normalization and
extension scalars in `WholeModel`. Using one summand per class at the
identity parabolic, the self-map on every copy acts by the packet character
at $s+a$. The finite-rank trace identity allows the order of composition
in the twisted distribution to be reversed. `traceSum_eq_of_acts` now
sums the scalar contributions over all occurrences. Multiplication by
the inverse kind index gives exactly the table distribution at $s$ on
**all** tests. This calculation uses no character relation as an input.

Substituting in `OperatorTests` proves `OperatorTests.packet`. The mixed
test lemmas give ECR1, ECR2, ALIR and the even determinant action. The
identity model also forces equality of the characters on repeated labels.
Finally, `MixedTests.matches` applies [packet determination](PacketDetermination.md)
through `MixedTests.determines`. Every packet realizing a function satisfying
the comparisons for these operators matches the given table up to an
equivalence preserving labels and characters. The identity model is an
assumption on that table, including its characters. This argument neither
constructs the model nor assumes multiplicity one.
