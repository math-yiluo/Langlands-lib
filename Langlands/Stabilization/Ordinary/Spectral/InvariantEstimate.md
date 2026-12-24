# Multipliers in the recursive spectral forms

Arthur, *A stable trace formula I*, pp. 141–142, defines the proper
terms of (10.14) by evaluating lower stable forms on transfers. For a
link `E`, `E.Matches x y` asserts that the two level tests are images
of tensors satisfying `IsTransferAt`. The chosen representative always
matches. `Diagram.endoscopic_match` expresses (10.14) on any family of
such pairs, both at one radius and for the full forms. The hypotheses
on orbital rows and vanishing on the lower unstable subspaces let
`Link.eval_match` replace each chosen representative by its matching
counterpart without changing the evaluation.

For Proposition 10.5, `OrdinaryEstimate` is the multiplier estimate
input from Proposition 3.1, in the strip model of `TailEstimate`, on
the ordinary invariant forms of `InvariantTuple`. A family of linear
operators `M` on level tests specifies the multiplier action. `Compatible`
requires coordinates as in `MultiplierShift`, agreement of the shift
radii, the orbital rows and lower stability, and matching after applying
the original and shifted multipliers to a test and its representative.

`Compatible.proper` applies the multiplier estimate for the lower
residual form to the chosen representative. Matching gives agreement
of evaluations, so `Shift.estimate` transports the estimate. Scaling
by the endoscopic weights and adding the finitely many proper terms
preserve the estimate. `Compatible.residual` proves the result by
well-founded induction using the rank decrease at every proper class
and subtraction from the ordinary estimate. In the quasisplit case
(10.15) identifies the endoscopic form with the ordinary one. In the
other case only the proper terms occur.

`Compatible.stable` and `Compatible.endoscopic` combine these deductions
with the nonnegative sum identities of `InvariantSupport`. The support
hypothesis enters only the sum identities. This is a conditional
reduction. It assumes the diagram, multiplier operators, ordinary
estimate, compatibility and support, and does not construct these
inputs for general groups.
