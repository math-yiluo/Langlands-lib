# The proper Levi terms in the ordinary trace recursion

`OrdinaryLeviExpansionStatement` combines the construction of the trace
with the induction step of James Arthur, *A stable trace formula I.
General expansions*, §10, Theorem 10.1 and the remark following it
(pp. 131–136). It uses the geometric part of Theorem 9.1 (§9,
pp. 114–115) for the Levis in (10.8) which do not come from \(G\).

Fix a solution of the ordinary coefficient recursion with its compatible
levels, an ambient setting \(i\), its invariant trace \(I\), and traces
\(B_e\) for its proper elliptic endoscopic data. Assume the full residual
of each \(B_e\) is stable. The conclusion gives a unique trace step with
these invariant and lower values. It satisfies (10.1), (10.2) and the
matched-test formula for (10.6) in `AuxiliaryTraces.Equations`. On each
test \(f\) the proper Levi expansions are

\[
 I^{\mathcal E}(f)-I^{\mathcal E}_{\rm orb}(f)
    = X.\mathrm{endoscopicSum}(f),\qquad
 S^G(f)-S^G_{\rm orb}(f)=X.\mathrm{stableSum}(f).
\]

The first equality is (10.3) for arbitrary \(G\). The second is (10.4)
for quasi-split \(G\). Both sums use the conventions of
`GeometricLeviExpansion`, in particular the ratio
\(|W_0^M|/|W_0^G|\) from pp. 135–136 in place of the product printed
in (10.3) on p. 131. The conclusion includes `X.Inputs` for the
constructed trace at every test. If \(G\) is quasi-split and
`X.StableLocal` holds, the stable sum reduces to the identity datum
as in (10.5), and the difference vanishes on stably null tests.
This last hypothesis includes vanishing for proper data.

## Inputs of the induction step

The family satisfies `OrdinaryFamily.Inputs`. In addition to stability
of the smaller full residuals, `TraceInputs` requires the following.

* The orbital residuals on the immediate auxiliary groups are stable.
  Each inner Levi system is identified, including its coefficient case,
  with one in the same solution. On each such proper Levi the orbital
  residual is stable when defined and the proper datum weights are
  nonzero. The auxiliary induction permits the quasi-split step at
  equal derived dimension for a non-quasi-split source.
* On each test the weighted local terms have the support required by
  `WeightedSupport`. For quasi-split \(G\), `InvariantTrace` supplies
  the invariant geometric expansion after subtraction of the ordinary
  orbital form, together with the local identities on ordinary indices.
* `AuxiliaryRows` supplies matched tests \(g_e\) and the smaller stable
  expansions (10.4) of the differences for \(B_e\) on those tests.
  It identifies the auxiliary Levi labels and Weyl ratios. The extension
  support, the two sets of orbit identifications and transports, the
  local formula and the quasi-split term identifications are inputs to
  the rearrangement of (10.8)–(10.9).
* In the quasi-split case every Levi in the comparison comes from \(G\).
  For a missing Levi otherwise, `GlobalLeviValue` identifies each
  invariant row with `geometricForm` for the same twist, Levi map,
  test space and test \(f\). The witness supplies the marking, global
  tests, geometric induction and stable splitting of §9, and a stable
  index. The scalar is indexed by the value of that form. Theorem 9.1
  then gives its vanishing.

The local identifications, support hypotheses and smaller expansions
have to be supplied for the chosen data. The assertion concerns one
induction step and leaves the invariant trace as input.
