# Applying parabolic trace formulas to the principal terms

`principalTrace` proves [the two principal trace identities](LocalPrincipalTrace.md).
It applies `principalTrace_of_inductionTrace` to the parabolic chart formulas
[`ordinaryInductionTrace`](../SimultaneousTransfer/OrdinaryInductionTraceProof.md)
and [`inductionTrace`](../SimultaneousTransfer/InductionKernel.md).

For the classical side use the ordinary formula with the inducing
representation given by the normalized Jacquet module of the full restriction
to the identity subgroup. The measures and half character agree by the
ordinary descent data and `TraceCharts`. The formula uses admissibility of
the Jacquet module and its induction even when the restriction is reducible.

For a stable cut the GL proof transports the induced representation by
`Y.target.symm` and evaluates its sections in the same coordinates. The
chart root is multiplicative because `TraceCharts.cutRoot` identifies it
with the pullback of the block half modulus.
`TwistedVanDijk.parabolicProduct` expresses a parabolic element as a Levi
block times a unipotent element, and projection recovers the Levi block.
This computes the inducing action as the chart root times the normalized
Jacquet action. Conversely any function with this covariance and a uniform
open stabilizer pulls back to a smooth section by `Induction.smoothFunctionOf`.

The unsigned operator pulls back the argument by the inverse twist and
applies the Jacquet coefficient operator. The identity `diagonal_eval`
identifies evaluation of the diagonal block with the block of the evaluated
family, using the equality of the reflected cut and the original cut. Thus
the twisted chart formula applies with exactly `Y.jacquetOperator s` on the
Levi. Finally `twistedDistribution_comp_equiv` transports the ambient trace
to `Y.cutTerm`, including its test pullback and pushed Haar measure.
