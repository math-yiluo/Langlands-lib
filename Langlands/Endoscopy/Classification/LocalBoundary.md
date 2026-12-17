# The two packet hypotheses and their degree boundary

`LocalBoundaryStatement` is a conditional specialization of the standard-degree induction in `Classification.Induction`. It addresses the differing quantifiers of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Hypothesis 1.10.4 (pp. 32–33) and Hypothesis 5.1.1 (p. 97), with the character relations of §1.6 (pp. 21–23) and the two intertwining relations of §1.10 (pp. 29–33). The examples are applications in low degree.

## General boundary

Fix `L : LocalSystem W` and `C : Comparisons W` and set `A = L.claims C`. For every classical index $G$, `L.Boundary C G` asks for the following results.

1. `A.Hypothesis1104 G` is equivalent to `L.PacketInput G`. For the fixed assignment this requires the pairing and (ECR1), (ECR2), (A-LIR) on the tempered parameters of $G$ and on **all** parameters of **all** classical groups of strictly smaller standard degree.
2. `A.Hypothesis511 G` is equivalent to `L.TemperedInput G`. For every classical group of degree at most that of $G$, each tempered parameter must have both character relations on the same packet and pairing, with that packet presented as a subset of the tempered dual. The subset uses precisely the original labels and its pairing pulls back to the occurrence pairing.
3. Given `A.Below G` and `L.Early C G`, both hypotheses hold in both formulations, and `A.LeviPackets G` holds. This provides the three inputs to `A.Steps.co` without assuming that step. `Early` ranges over all indices of the current degree. Its implications require only smaller conclusions and, for the tempered implication, the restricted comparison. In particular the second hypothesis does not follow here from the first alone.

These statements test a proposed common assignment. They do not produce the analytic data or establish the remaining implications listed in [LocalSystem](LocalSystem.md).

## Actual Weil group and the standard planes

Over `localWeilGroup F` for a `PadicField F`, the assertion includes temperedness of the [Deligne plane](LocalPlane.md) on $\mathrm{SO}_3$, and co-temperedness and failure of temperedness of the Arthur plane. In addition, `L.PlaneCases C` asks for three conditional consequences.

* At split $\mathrm O_2$, `Below` and `Early` give the character identities and tempered subset on the Deligne plane of $\mathrm{SO}_3$, a different family of the same degree two. For every matching principal pair, `PlaneCharacter` gives the extended character as the unweighted sum of the packet characters.
* At split $\mathrm O_4$, the corresponding assumptions give the relations on the entire residual group of the $\mathrm{GL}_1\times\mathrm O_2$ Levi, and on the Arthur plane of $\mathrm{SO}_3$, now of strictly smaller degree. For all residual parameters and $s$, `OrthogonalPlane` requires

  $$2 f'_{\mathrm O_2}(\psi,s+s_\psi)=\sum_j\langle s,j\rangle\,\Theta_{\pi_j}(f)$$

  on the permitted component for $s$ and every ordered matching pair for the embedding at $s+s_\psi$. Occurrences are counted with multiplicity.
* With all nine `A.Steps`, the Arthur plane has both `Scalar` and `ALIR`. This last application uses the full staged induction, separately from the two early conclusions.
