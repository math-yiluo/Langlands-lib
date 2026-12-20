# The scalar relation from the distributional one at a multiplicity-free packet

`Langlands.Endoscopy.Classification.TraceScalarStatement` is the passage from the distributional local intertwining relation (A-LIR) to the scalar one (LIR) in Lemma 1.10.2. It is stated for the case where the packet is multiplicity free, which Remark 1.10.3 covers. The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, §1.10, Lemma 1.10.2 and Remark 1.10.3, pp. 30–32. The predicates are those of [the local intertwining module](LocalIntertwining.md).

This file states the result and does not prove it.

## Statement

Fix a packet table `B`, transfers `D`, operator data `R : D.Operators` and an input `x`. Assume:

1. the Haar measure `(B.group x).haar` is regular (`MeasureTheory.Measure.Regular`);
2. `D.ECR2 x`, the second endoscopic character relation at `x`;
3. `R.ALIR x`, the distributional relation (A-LIR) at `x`;
4. `(B.packet x).MultiplicityFree`: no irreducible class occurs twice in the packet at `x`.

Then for every presentation `p` of `x` and every `N : p.Counts` for which a splitting `R.Splitting p N` exists, `R.Acts p N` holds. That is, for every word $u$, every occurrence $j=(i,b)$ (a residual occurrence $i$ of class $c$ and a summand $b$ of the induction from $c$) and every intertwining map $\iota$ from the model of the marked summand `N.label c b` into the induction `R.ind p c`,

$$T_{u,c}\circ\iota=\langle s_u,\pi_{N.\mathrm{matchOcc}\,j}\rangle\cdot\iota ,$$

where $T_{u,c}$ is `R.selfMap p u c`, the normalized operator composed with the fixed extension, and the scalar is `B.sign x (N.matchOcc j) (p.component u)`. In the notation of the source this is (LIR):

$$\langle\tilde u,\tilde\pi_M\rangle R_P(w_u,\tilde\pi_M,\psi_M)|_\pi=\langle s_u,\pi\rangle_\psi\cdot\mathrm{id}_\pi .$$

The conclusion holds for every embedding $\iota$, not only for the inclusion of a chosen splitting.

## The hypotheses compared with the source

Lemma 1.10.2 assumes ECR1 and ECR2 and two multiplicity-free conditions: each induction $I_P(\pi_M)$ is multiplicity free, and inductions from inequivalent $\pi_M$ have no common irreducible summand. It then proves that A-LIR and LIR are equivalent. The statement here proves the direction from A-LIR to LIR. It replaces the two conditions on the inductions by multiplicity freeness of the packet at `x`, which implies them. The field `N.matchOcc` is a bijection from pairs (residual occurrence, summand) onto the occurrences of the packet at `x`, and `N.preserves` makes it preserve labels. So distinct pairs carry the labels of distinct occurrences, and these labels differ when the packet is multiplicity free. Hence the summands that a splitting realizes in one induction are pairwise inequivalent, and so are summands of inductions from different residual occurrences. For this reason neither `N.MultiplicityFree` nor `N.Disjoint` is a hypothesis.

Multiplicity freeness of the packet also removes the last step of the source proof. There the coefficient $c_\sigma$ is first identified with the average of $\langle s_u,\pi\rangle_\psi$ over the fiber of $\sigma$, and a root-of-unity argument based on the multiplicativity of $u\mapsto\langle\tilde u,\tilde\pi_M\rangle R_P(w_u,\tilde\pi_M,\psi_M)$ then forces each term to equal $c_\sigma$. When every fiber has one element, the average is the single sign and no multiplicativity is needed. By Remark 1.10.3, the packets of tempered parameters are multiplicity free (Arthur, *The endoscopic classification of representations*, Theorem 1.5.1 (b); Mok, Theorem 2.5.1 (b)), so the statement applies to them.

The source argues by the linear independence of the characters of inequivalent irreducible representations. In the Library this independence is `Langlands.Character.FiniteFamilyLinearIndependenceStatement` (Bernstein and Zelevinsky 1976, Proposition 2.19), proved as `Langlands.Character.finiteFamilyLinearIndependence`. It is formulated for a regular Haar measure, which is why regularity is the first hypothesis. The characters `LocalGroup.theta` of the packet members are the distributions `Character.distribution` of their models for the Haar measure of the local group.

ECR1 is not assumed: the argument uses only the expression of the left side of A-LIR as a sum of characters over the packet, which ECR2 gives. `R.ALIR x` already contains `R.Compatible x`. The conclusion needs only a splitting for `N`, not the sign compatibility in `R.Realizes p N`.

## Related results

`Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators.alir_of_scalar` proves the converse direction, from `R.Scalar x` to `R.ALIR x`, under ECR2. Both directions pass through `Langlands.Endoscopy.Classification.LocalIntertwiningStatement`, which identifies the packet side of A-LIR with a sum of traces of the self-intertwining operators over residual occurrences.
