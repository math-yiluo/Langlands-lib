# Levi pair classes for the ordinary trace and the enlarged level

`ordinaryPairApplications` proves
[`OrdinaryPairApplicationsStatement`](OrdinaryPairApplications.md).
It gives finite support of the products on the extension side and
the existence of `PairClasses` for the summands used in the two
applications of Lemma 10.2 in James Arthur, *A stable trace formula I.
General expansions*, §10, pp. 132–135 and 139–140. These are the
`support` and `pairs` requirements in `TraceData.Rows` and
`StableLevels.ComparisonRows`. The remaining identifications in
those structures are separate hypotheses of the inductions.

## One comparison for both ranges

`realize_pair_classes` handles the shared argument. Apply
[`ordinaryRecursion`](OrdinaryRecursionProof.md) to the extracted invariant coordinates of each
solution. This gives the coefficient inputs and matching transfers
for the two systems. Normalization on the first system comes from
its ordinary inputs.

For a left label \(x=(e,j)\), write \(J_x\) for the prescribed test
and \(k\) for the range. Suppose the desired summand is
\[
 s(e,j)=\sum_{d\in J_x.\mathrm{domain}}
          b_k(d)\,J_x.\mathrm{value}(d),
\]
where \(b_k\) denotes the residual coordinate of the coefficient
problem in \(J_x\). The equality in `Realizes` identifies this whole
test with the one given by the comparison rows `H`. Rewriting the
bundle changes the domain and the values together, so the product
becomes `H.term k U.b x` by definition. Function extensionality now
identifies \(s\) with the family of these sums. The same rewrite
transports the finite support hypothesis at each \(x\).

The last assertion of [`ordinaryPairClasses`](OrdinaryPairClassesProof.md)
applies to the two solutions, the compatible choices and the right
coefficients specified by `H.Coefficients k V.b`. It gives support
on the right and common class values for this family \(s\).

## Identifying the two summands

For the trace row, `inner_restrictions` uses the equality of the
Levi problem together with its Levi system in `InnerLevis` to
transport the restriction laws from `Levels`. These laws and
`StableLocal` give the orbital sum by the first assertion of
`ordinaryPairClasses` at `prime e j`. The identity-datum value at
the auxiliary test \(g_e\) is the one in `StableTest.trace`, and
`b` is the orbital residual coordinate. This is the summand of
(10.5) used to pass from (10.6) to (10.8).

For the level row, use the second assertion of `ordinaryPairClasses`
at the next auxiliary setting with the quasi-splitness of its Levis,
the given `StableInputs` and the finite product support at the
chosen prime Levi index. Here `bEll` is the elliptic residual
coordinate on the enlarged problem. The equality expresses
`stableSummand` as the sum of these coordinates times
`levelStableValue` on the enlarged stable basis, exactly the terms
of `StableTest.level` for the rearrangement of (10.12).
