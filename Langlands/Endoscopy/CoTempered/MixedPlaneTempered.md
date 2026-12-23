# Temperedness on the original side of the exceptional mixed comparison

`MixedPlane.TemperedPair` records the distinction of the two Weil labels,
temperedness of both original smaller parameters, and the tempered subset
property for their packets, including multiplicity freeness. This is a
derived step for the comparison in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§7.6, proof of Lemma 7.6.1, p. 134. It uses the tempered input and the
one-block comparison of §§5.1 and 6.2.

`singleResidual` uses the empty remaining multiset and chain endpoint two.
After the swap the inducing parameter has the single block with lengths
$(2,1)$. In `residualTempered` the presentation trace on the Arthur
$\mathrm{SL}_2$ is therefore constant. The defect trace identity and the
zero-defect criterion of `DeligneDetection` imply triviality of the action.

`Conditions.temperedPair` uses the degree bound from `residualDegree` to put
both groups above degree two. The GL line has length one. Equality of the
two Weil labels would force the inducing group to have degree two. The
added blocks and their duals have Arthur dimension one, so the larger of
the two smaller parameters is tempered as well. For each parameter the
component temperedness input gives multiplicity freeness and component
tempered members. The binary bound excludes the abelian index-two case,
which gives temperedness for the full center.

`TemperedPair.diagram` applies `starRefined` using multiplicity freeness
of the entire inducing packet, together with the one-block, residual
duality and regularity theorems. Normalization and the refined input for
the chosen member are hypotheses.
