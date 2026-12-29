# A fixed product of GL blocks in Levi coordinates

`Langlands.Endoscopy.Tempered.MixedBlockChartStatement` concerns the general linear part of a proper induction. It relates [`MixedBlockActionStatement`](MixedBlockActionStatement.md) to the cycle comparison used in [`MixedTransferActionStatement`](MixedTransferActionStatement.md). This is a derived calculation for the use of Lemma 6.3.1 (pp. 106–107) and Theorem 1.8.1(1) (p. 27) in Appendix D.2 (pp. 181–182) of AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), with the conventions of §§1.7 and 1.10 (pp. 24 and 29–30).

## Input coordinates

Take an operator at each residual support class and assume the residual packet has an occurrence. The lift acts by $\theta$ on the GL product and by conjugation on the residual group. A measure-preserving chart $\alpha$ identifies the GL product with a product of matrix groups of widths $d_k$ and carries $\theta$ to a signed permutation, using the pinned twist for a continuous field involution. The permutation preserves widths. Assume a representation equivalence $e_0$ in these coordinates with the external tensor product of the given admissible irreducibles. The individual representations have one-dimensional Whittaker spaces with chosen nonzero forms, for character data preserved by the twist. Smaller tempered ECR1 is an input.

## Output

The GL automorphism has a positive period. The pulled-back product functional is nonzero and specifies a unique extension $U$ of the **whole** GL representation. Any Whittaker form on the original GL product is fixed by $U$ if the subgroup and character realize each matrix factor's Whittaker subgroup and character on its coordinate axis. This also applies to the GL hypothesis in `MixedTransferActionStatement`.

The theorem gives cycle coordinates with the rotation, sign sums, width-weighted parity and change of signs written explicitly. The original product Haar measure goes to the iterated product measure. Each cycle width is strictly smaller than the ambient degree. The representation from the first place of the cycle, expressed at that width, is admissible, irreducible and fixed by the wrap automorphism. A cycle of zero sign has identity wrap, so no individual self-duality is imposed there.

For each such representative require `IsBlockCharacterSource` for a specified relation `Single`. For identity wrap this uses the ordinary character. For nontrivial wrap the source must include the indicated descent of a Whittaker-normalized twist and the principal or composite matching input of [`GLCycleSourceStatement`](GLCycleSourceStatement.md). The principal case uses smaller tempered ECR1. In the composite case the identity `Q.Identity` is explicit.

`MixedLevi.CycleTarget` supplies the orbital families in these very coordinates, single transfers, the target distribution with its tensor formula and the full point-group normalization on supported matching tests. Then `MixedLevi.CycleComparison` holds for the twisted character of $U$ in the original GL coordinates. In particular the source cycle totality and character product are conclusions. The statement does not construct these orbital and single-group inputs or the initial chart of the Levi.
