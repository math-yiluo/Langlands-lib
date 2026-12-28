# Recovering the initial row from the original Jacquet data

`InitialOriginalStatement` supplies `InitialDirect.AtRow` for a prescribed system of parabolics. It is a derived step in the use of Aubert duality in AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124, for the initial case of §7.3. It concerns the data used to reconstruct the standard module. Almost supercuspidality enters when applying the initial row to the scalar computation.

Fix a local system with point universe $g$ and carrier universe $\max(g+1,r)$, an index, standard modules, a common field, a scalar packet case in the corresponding scope, a family of Aubert data and a `StarPowerRow` $H$ with its labels. Fix parabolics $P$ of the inducing group. Let $J$ be the original table over the field of the factors and $Q$ an induction tower on it. Use the following two sets of lines.

* `use` consists of the labels present at length one in any tempered good-parity occurrence, together with the marked label in the good-type odd case if it is absent at length one in $\phi_0$.
* `isolated` consists of `initialGaps` of $\phi_0$, together with the marked label in that same good-type odd case if it is wholly absent from $\phi_0$.

Fix a bicontinuous field automorphism, let $\varphi_b$ be `dualAction` in the table rank, and take $N$ to be the conjugation of the Jacquet operators of $H$ by its permutation in the convention of `InitialAction.transport`. Assume the following.

1. Ranks are the dimensions of the named Weil classes. The attachment satisfies `AttachedRank`, the segments satisfy `SegAttached` for the canonical local field data, and $J$ gives the actual Jacquet counts. Require `InitialAction.Entries` for $\varphi$ and the duality of the matched swap. Pullback by `dualAction` of every attached model must be attached to some label related to its original label by `InitialDualTrace` in that direction.
2. At the group of the swapped occurrence the table has `LeviMatch` for parabolics heterogeneously equal to $P$. Assume `InitialDirect.LocalInputs` on the row, including standard modules, fixed discrete occurrences, absence transfer and the single-pair segment data.
3. On `use`, $Q$ realizes the full induction counts at length one and satisfies `InitialCut.Line`. On `isolated` its retained columns satisfy `InitialMovement` for the inverse permutation. Require the `InitialLift.Inputs.words` condition on this original tower. In particular the reduced source contains the label at length one, the reduced target has at most one copy, $m+y>0$, the next zero power vanishes, the ascent coefficient is nonzero and the groups are connected by $m+y$ cuts. Both operator tests are on the dual labels using $N$.
4. Assume `InitialMoves.Inputs` for the table with the same Levis and ranks and segments pulled back by $\varphi_b$, using the segment labels of the given row.

Then the local inputs and the required negative models with a tower satisfying all of `InitialChosen.Routes` hold for $H,P$. In particular no choice of literal negative twists is needed in the hypotheses of the moves.
