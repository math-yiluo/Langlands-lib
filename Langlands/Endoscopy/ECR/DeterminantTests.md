# Determinant twisting and the opposite component

For even orthogonal groups the tests in (ECR2) of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §1.6](https://arxiv.org/abs/2410.13504v3) must be supported on the component given by the determinant of the occurrence vector. The index of the identity component is written $0$ in $\mathbb Z/2$. `support_of_component` gives the required support from the pointwise vanishing condition `OnComponent`.

`ComponentTests` asks that restricting to either component preserve the test predicate and that characters add on pointwise sums of tests. Restricting to the two indices $d,d+1$ then splits every evaluation. This also works when one of the components is empty.

`DetTwist` models the determinant involution on classes and its trace law for tests on one component. Motivated by Remark 1.6.2(1), `PacketAction` requires a permutation of occurrences over this involution. Its precise pairing rule is an additional hypothesis. At $x$ the pairing is multiplied by $(-1)^{\det x}$. The operation $D$ on labels must commute with the two twists, with the target twist acting by relabeling finite formal sums.

`PacketAction.vanish` gives zero for the unnormalized weighted sum on the opposite component. The proof first extends the trace law by linearity using induction on finitely supported functions. Reindexing by the packet permutation multiplies each term by

$$
(-1)^{\det x}(-1)^{\det x+1}=-1.
$$

Thus twice the sum is zero. The singleton operation always commutes with the twist, giving the same vanishing for the target packet itself. These are conditional calculations and make no assertion of twist compatibility for any particular parametrization, parabolic induction or Jacquet operation.
