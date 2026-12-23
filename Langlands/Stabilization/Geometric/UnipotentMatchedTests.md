# Evaluation of a projected auxiliary term

The passage from the stable terms on the extensions to the original-place
factor on a Levi in Arthur, *A stable trace formula I. General expansions*,
§10, pp. 139–140, uses transfer and constant terms. The lemmas here isolate
the linear operations in that step. The basis and induction conventions
are those of `DistributionBasis`, `AuxiliaryTransfer` and `LeviInduction`,
using the expansion of §5, (5.3).

`AuxiliaryTransfer.MapsPart` says that every defined image of a stable
basis index over the auxiliary part lies over the chosen original part.
This is the forward condition. `IdentityAuxiliaries.reflects` goes in the
other direction. For matched tests, `project_eval` uses `StableSpan` to
reduce any stable vector to stable basis vectors. If the image is absent,
`MatchesBasis` gives zero on the auxiliary test and `imageVector` gives
zero on the original test. Otherwise the image belongs to the chosen
part and both sides evaluate the same target basis vector.

`LeviInduction.indΔ_eval` expands the transfer row. On a unipotent part,
`SupportedAt` reduces the sum over induced parts to its single possible
term. The constant term identity then gives each ordinary evaluation and
basis reconstruction gives the endoscopic evaluation. Off the unipotent
part, the converse support hypothesis kills every projected vector.
`StableLevel.ConstantTerms.image_eval` also handles the full-group term,
where the projection simply tests equality of parts.

`IdentityAuxiliaries.TestLaws` collects the support, transfer, stable span
and stability hypotheses. Its `matched` construction chooses transfers of
a test and constant terms for the base and auxiliary tests. For **any**
such choices `Matched.flag_eval` uses stability of the distinguished image
and the two calculations above to evaluate the flag before induction on
the matched tests. This requires stable support at the enlarged auxiliary
levels. Equality of evaluations across different Levi presentations is a
separate transfer input.
