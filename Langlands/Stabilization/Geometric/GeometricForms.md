# Invariant, endoscopic and residual geometric forms

These are the forms used in James Arthur, *A stable trace formula I.
General expansions*, §2, pp. 28–30 and 35, (2.5), (2.6) and (2.11),
and §7, pp. 95–97, (7.5), (7.6) and Lemma 7.2.

`C.invariantBlocks k` reconstructs the distribution on each semisimple
part from its invariant coordinates in range `k`. `C.invariantForm k` sums
the evaluations of those distributions. If the group is quasi-split the
defining condition for `C.endoscopicForm k` is equality with the invariant
form. In that case `C.residualForm k h` subtracts the weighted proper
contribution from the invariant form. This defines the prospective stable
form without presupposing stability. In the other case the endoscopic
form consists precisely of the proper contribution.

`C.FormSupport k` requires local finiteness of the invariant input parts,
discreteness of the smaller stable inputs and bounded inverse images on
parts for the auxiliary transfers. These are the inputs for the use of
`blockSum`. In order to identify the proper contribution with the sum of
transferred stable forms one also needs the matching law of
`ProperTransfers` and the stable expansion on each smaller group.

The three `Term` definitions are the individual summands on the respective
bases. The residual summand uses all extended indices. `C.Covers k E L`
expresses the support conditions needed to restrict the invariant and
endoscopic sums to `E` and, in the quasi-split case, the residual sum to
`L`. In particular it does not require the residual support to lie in
the stable subset.

All expressions are written on the ambient test module using the given
coordinates, including their zero extensions. The elliptic forms in (7.5)
are their restrictions to the admissible submodule. The orbital forms in
(7.6) use the full test space. The normalization of the basis distributions
and the weights is inherited from the coefficient and transfer data.
