# Proof of compact trace transfer

`traceTransfer` proves `TraceTransferStatement` for formula (1) of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.5, p. 1196. The geometric and single-group inputs are those of
`TraceTransfer`.

`LocalComparison.Matches.eq` evaluates the given transfer representative
by `Matching.IsTransfer.eval_apply` (module `RowRestrictionProof`) and
compares with the regular rows for the endoscopic compact theta.
Determination by those rows, `Matching.Determines.eq_of_eval_eq` (module
`TransferDescent`), gives equality in the stable quotient.

On a real argument $y$, the tempered specialization of `compactComparison`
(module `CompactComparisonProof`) identifies the ordinary compact character
with $\tau_y$ on the transfer of $x_M$ (`TraceLine.ordinary_trace`). The same
specialization with the stable projection in place of transfer identifies
the auxiliary compact character before subtraction. By `subtract_linear`
(module `InnerStabilityProof`), subtraction commutes with $\tau_y$. The
stable theta identity `TraceLine.stable` therefore gives the trace on the
projected auxiliary input at each translate (`TraceLine.stable_trace`).
Every translate projects to $t$ over the inducing Levi, by
`LocalComparison.unique`, and the datum there is `P.M`, by
`LocalComparison.datum`. Hence the same coefficients occur in the trace sum
and in `thetaE`. Bringing the sum under the linear maps and using the
geometric equality at $t$ gives `TraceLine.endoscopic_trace`.

The ordinary compact recursion preserves meromorphy by
`CharacterMaps.compactInvariant_meromorphic` (module `CompactSpectralProof`).
For the endoscopic sum, apply the same result before `subtract_meromorphic`
(module `InnerStabilityProof`), then take the finite weighted sum.
`meromorphic_eq_of_real` (module `CompactSpectralProof`) propagates agreement
on real arguments to every punctured neighborhood and yields equality at
points where both functions are continuous (`TraceLine.continuation`). On the
contour apply this at each selected regular parameter, then apply
`contourCoefficient` to the equal functions.
