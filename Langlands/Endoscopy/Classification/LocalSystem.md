# Local inputs to the induction on standard degree

This module specializes `Classification.Induction` in the nonarchimedean setting of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3). The inputs are those of §§1.5–1.6 (pp. 19–23), §1.10 (pp. 29–33) and Hypothesis 5.1.1 (p. 97). The separation into stages is an organization of the dependencies, especially the distinction between Hypothesis 1.10.4 and Hypothesis 5.1.1.

## What is specified

A `LocalSystem W` supplies `table K`, `transfer K` and `ops K` for every coefficient field tag. `presents` requires the trace and temperedness comparisons in `PacketTable.Presents` at every key. The system contains no proofs of the character or intertwining relations. It allows the proposed packet to be tested before proving unitarity, as required by Remark 1.10.6 (p. 33). The mathematical realization of the groups, catalogs, extensions, transfers and normalized operators has the obligations explained in [LocalPackets](LocalPackets.md) and [LocalIntertwining](LocalIntertwining.md). Even when an implication holds for arbitrary such data, instantiating it in the classification requires those identifications.

For `L : LocalSystem W`, `G : Index (Quadratic W)` and `ψ : G.Param`, write `x = G.key ψ`, `B = L.table G.extension`, `D = L.transfer G.extension` and `R = L.ops G.extension`. Every local predicate in `L.claims C` uses these same objects.

* `B.Paired x` uses signs on the full component quotient. `D.ECR1 x` and `D.ECR2 x` use the fixed principal and ordered endoscopic embeddings. Together they give `L.Character G ψ`.
* `L.Relations G ψ` also requires `R.ALIR x`, including compatibility of the packet with induction and the distributional equations of `LocalIntertwining`. The packet expression is tested on all tests and the endoscopic expression on the prescribed component with matching tensors. `R.Scalar x` concerns each summand. `R.InductionFree x` and `R.Disjoint x` encode the separate induction conditions of Lemma 1.10.2 (pp. 31–32).
* `(B.packet x).MultiplicityFree` means injectivity of the occurrence label. `B.TemperedMembers x` and `B.UnitaryMembers x` use the representatives of these labels. `B.TemperedSubset x` instead uses the image of the labels in admissible irreducible classes. Every element of this image must be tempered modulo the center, the map from occurrences to the image must be bijective and a character assignment on the image must give the very same pairing on pullback. This is distinct from bijectivity of the map **to characters**.
* For a co-tempered key, `d : B.Swap x` supplies a tempered parameter at the same index, the swap equality, and an identification of component quotients. `d.old` is a packet on the new presentation of the type needed for `ECR.WeilAubert.old`. It transports labels along equality of the groups and pulls back the original characters. The identification has to come from the actual interchange of blocks for the application to Theorem 5.4.1 (pp. 102–103). Neither the Aubert sign nor the new packet identities follow from the transport alone.

`L.PacketInput G` asks for relations on the tempered parameters of $G$ and on **every** parameter of every strictly smaller standard degree. `L.TemperedInput G` asks for the two character relations with the tempered subset on every group through the same degree, including different families of equal degree.

## Remaining implications

`C : Comparisons W` supplies three external predicates of type `Index (Quadratic W) → Prop`. Their interpretation must specify the restricted comparison usable before the tempered stage, the later unitarity input and the final spectral comparison. Write `A = L.claims C`. In the following table a row is universally quantified in `G`. These are the Lean obligations of `A.Steps` after unfolding the three external fields.

| Field | Type at `G` |
| --- | --- |
| `restricted` | `A.Below G → C.restricted G` |
| `tempered` | `A.Below G → C.restricted G → A.TemperedStage G` |
| `co` | `A.Hypothesis1104 G → A.LeviPackets G → A.Hypothesis511 G → A.CoStage G` |
| `prepare` | `A.Hypothesis1104 G → A.CoStage G → A.BridgeInputs G` |
| `bridge` | `A.Hypothesis1104 G → A.CoStage G → A.BridgeInputs G → A.CoRelations G` |
| `general` | `A.Below G → C.restricted G → A.TemperedStage G → A.CoStage G → A.CoRelations G → ∀ ψ, ¬ G.Tempered ψ → ¬ G.CoTempered ψ → A.Relations G ψ` |
| `late` | `A.Below G → A.AllParameters G → C.late G` |
| `unitarity` | `A.Below G → A.AllParameters G → C.late G → A.UnitaryStage G` |
| `finalComparison` | `A.Below G → C.restricted G → A.AllParameters G → A.UnitaryStage G → C.spectral G` |

For `L.Early C G` only the first two rows at indices `H` with `H.degree = G.degree` are required. In particular the available `A.Below H` concerns **strictly** smaller degrees. The final comparison at this degree cannot be obtained from those inputs by unfolding a field. Independence of a proposed proof of the restricted comparison from the desired local conclusions must still be checked in the realization.
