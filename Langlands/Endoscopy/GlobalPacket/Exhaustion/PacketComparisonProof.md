# Proof of the restricted packet comparison

`packetComparison` proves `PacketComparisonStatement`. That statement is an
implication whose hypotheses include `TraceMatchStatement`,
`TraceEquivalenceStatement`, `SumEquivalenceStatement`,
`HeckeEquivalenceStatement`, `PacketProjectionStatement`,
`HeckePartitionStatement`, `HeckeLevelsStatement`, `HeckeDiscreteStatement`,
`FixedRadiusStatement`, `HeckeJointStatement`, `HeckeOrdinaryStatement` and
`HeckeSplitStatement`. The proof applies these hypotheses and uses no proof
of any of them.

The proof fixes the entire radius and class fibre first. The `Partition`
part of the conclusion of `HeckePartitionStatement`, under the common norms
and the level character and fullness hypotheses, gives coverage of the fibre
at the levels. `HeckeDiscrete.operator_traceClass` uses the counted discrete
spectrum to obtain trace class on this fibre. The hypothesis
`HeckeDiscreteStatement` then supplies a unique trace functional on the
Hecke space for this fibre.

For a generator in the given spanning set, apply the ordinary clause of
the hypothesis `HeckeSplitStatement` to its level representative. Uniqueness
identifies the functional there with the one just obtained. The matching
identity of the split comparison and the assumed tensor identity have the
same weighted endoscopic component. Cancelling the same proper Levi remainder
on both sides gives the projected trace. The second conclusion of the
hypothesis `PacketProjectionStatement` writes it as the unordered sum over
the selected occurrences with their copies.

`linearTrace` proves linearity of each test trace using Bochner integration
on each vector, then trace linearity for trace-class operators. The lemma
`sum_on_span` extends the sum using addition and scalar multiplication
of summable families. This yields the trace formula for all symmetric
tests. Restricting the joint product, adjoint and isometry hypotheses to
the selected copies gives the remaining inputs of the hypothesis
`HeckeEquivalenceStatement`, applied with `TraceMatchStatement`,
`TraceEquivalenceStatement` and `SumEquivalenceStatement`. It supplies the
intertwining equivalence onto the Hilbert sum.
