# Signed permutations of the general linear blocks

`Langlands.Endoscopy.Tempered.SignedCyclesStatement` is the finite combinatorial reduction for the Weyl action on the inducing classes in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix D.2, pp. 181–182. The permutations and the individual flips are motivated by §1.10, pp. 29–30, including the determinant issue in Remark 1.10.1. In that section the general linear block parameters are irreducible and conjugate self-dual. The reduction here allows an involution on the labels, so it also handles cycles involving pairs of distinct dual labels.

The finite set $I$ indexes **occurrences**, including all repetitions. With an involution $\theta$ on the entries, the convention for `signedAction` is

$$
(w_{\sigma,\epsilon} f)_i=\theta^{\epsilon_i} f_{\sigma(i)},\qquad
\epsilon_i\in\mathbb Z/2.
$$

Applying $w_{\tau,\delta}$ after $w_{\sigma,\epsilon}$ therefore gives the index permutation $\sigma\tau$ and sign vector $\delta+\epsilon\circ\tau$. The statement gives a positive common exponent for the action, independent of the entries and involution.

`CycleCoordinates.pos` enumerates all the occurrences, cycle by cycle, with the permutation advancing by `finRotate`. Each length is $m_j+1$, so fixed points are included. `CycleCoordinates.read` applies a change of sign separately at each position, leaving position zero unchanged. In these coordinates the action is a rotation with a single possible twist at the last output, exactly the order of `CycleExtensionStatement`. The twist exponent is the sum of the signs around that cycle. The sum of the signs weighted by any permutation-invariant parity $d_i$ equals the sum of the cycle signs weighted by $d$ at their initial positions. Taking $d_i$ to be the block dimension modulo two tracks the block contribution to determinant parity once the determinants of the lifts are known.

If the tuple of labels is fixed by the signed permutation for the label involution $D$, every changed label on a cycle equals its original initial label. A negative cycle forces that label to be fixed by $D$. For general linear blocks one can use this per dimension, with conjugate duality on the labels and the pinned twist on the group entries. Identification of the given Weyl action with these coordinates and compatibility of its transfer factors remain separate hypotheses in such an application.
