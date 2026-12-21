# Computing the initial scalar on the chosen Jacquet row

`starBranches` proves [StarBranchesStatement](StarBranches.md) by applying
[StarStepsStatement](StarSteps.md) on `starScope L G dom` with the given
Jacquet rules, step lemmas, assignment `U.Assigned` and packet hypothesis
`L.PacketInput G`. It remains to construct a `StarStepRow` for every marked
case in this domain.

## Selecting the inducing row

For a case `c`, write \(x\) for `c.key` and \(y\) for `c.pres.residual`.
The domain retains `dom` and requires `InRange G x`. Thus \(x\) is
co-tempered and either its group is \(G\) or its degree is strictly smaller.
We retain this disjunction for `StarStepRow.bound`. In either case the
balance equation of the presentation gives, via `residualBound`,
\[
  \deg(y.G) \leq \deg(x.G) \leq \deg(G).
\]
The separate hypothesis `co`, applied to the in-range key and its
presentation, gives co-temperedness of \(y\). These two proofs select the
row `U.source y h hc` and the corresponding `StarRowInputs` witness `R`.
Proof irrelevance lets us reuse `R.exchange`, `R.middle` and `R.lifts`
for every proof of the same degree bound. We take the block trace
independence hypothesis at \(y\).

## Using one tempered occurrence

The proof passes the parabolics, Jacquet table, previous derivative rule
and label comparisons from `R` to the step calculation. Its `lifts` field
must work for any [JacquetSwap](JacquetSwap.md) `D` satisfying the
comparisons of [StarSwapStatement](StarSwap.md). The infinitesimal data,
row and duality agree with those of the assigned family. The occurrence
`D.occ` is the inverse image of `c.T.inducingOcc` under the occurrence
equivalence chosen from `D.assigned`. Its key is the tempered source
`(U.source y h hc).swap.original`, its group is the inducing group and
the model of its dual is identified with \(\pi_0\). The proof passes all
six comparisons to `R.lifts` for this very `D`.

Off the almost supercuspidal locus, the resulting `StarBranchInputs`
already give the first witness and the lifts for cases (a), (b) and (c).
The first two lifts retain the conditions on the output of `ascend` or
`prev` and its residual parameter. Case (c) uses the separate mixed lift,
so its replacement parameter need not belong to `starScope`.

On the almost supercuspidal locus, `X.initial` supplies `InitialTableInputs`
and an `InitialOrdinaryRow` for those inputs. It supplies `InitialSameTable`
conditionally on good type of the marked GL block. The proof passes that
implication unchanged to [StarPacketInitialStatement](StarPacketInitial.md),
along with the shape, direct sum and Weil spectrum hypotheses, `L.presents`
at \(y\) and `R.previous` on the same table. This gives `c.X.D.Equation`
and completes the construction. The conclusion is existence of
`StarPacketSteps` on the stated domain. The step and initial implications
and the local comparison data remain hypotheses.

The induction follows Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Lemmas 7.2.2–7.2.3 and §§7.3–7.6,
pp. 122–137. See in particular p. 125 for the tempered Jacquet module
and p. 126 for the distinction between the three replacements.
