# Determinants of fixed signed words with mixed GL slots

`MixedWordSignStatement` compares the two component tests used in the even orthogonal case of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Appendix D.2, pp. 181–182. This is a derived calculation. It uses the determinant convention on p. 20, the pinned representative of §1.7, p. 24, and the generators of §1.10, pp. 29–30. The latter discussion assumes irreducible self-dual GL blocks. Here the slots are individual catalogue blocks of a `ProperInduction` and may include non-self-dual blocks.

Write $b_j$ for the GL labels and $n_j$ for their dimensions. Use a `TensorCatalog` and `PacketCoordinates` for the table and assume the residual kind is even orthogonal. Let $D$ be a width-preserving signed permutation fixing the tuple of labels. More explicitly the label read from $D.\mathrm{perm}(j)$, dualized when $D.\mathrm{sign}(j)=1$, must equal $b_j$. Put $f_j=D.\mathrm{sign}(j)$. The vector `MixedLevi.wordComponent` pads the residual occurrence vector $s$ by zero and adds $f_j$ times the basis vector at the first inserted place of every good slot. This extends the formula in `PacketTable.Presentation.component` to the proper presentation.

The first two conclusions in $\mathbf F_2$ are

$$
\sum_{j\ \mathrm{outside\ good\ type}} f_j n_j=0,\qquad
\det(\mathrm{wordComponent}(p,f,s))=\det(s)+\sum_j f_j n_j.
$$

The first equality concerns the sum with all multiplicities. A self-dual block of the other parity has even dimension by the alternating form argument of Remark 1.10.1. Non-self-dual slots can have odd width. Their flips cancel in the sum because the signed permutation fixes the tuple and conjugate duality is involutive. The second equality follows by evaluating the determinant on the retained and inserted places.

For the last conclusion assume `OrderedSwap.Outer` at the residual key, excluding split rank zero. Take the full even orthogonal block chart of `MixedPinnedShiftStatement` for the given parabolic model. In particular the flag has no wing or last cut $m$ in dimension $2m+2$, the Levi section is the canonical stable product, and the ambient identity component maps exactly to the special group. The ambient and residual charts are multiplicative equivalences. The GL chart $\alpha$ is a continuous multiplicative equivalence and the matching of endpoints to slots preserves widths. The split frame uses the given square root of the discriminant.

One pure lift $w$ fixes the entire residual group and acts in $\alpha$ by the specified signed permutation with the pinned inverse transpose. It lies in the ambient identity component exactly when $D.\mathrm{parity}=0$. For any system of reflections matching the residual chart at this key and any $s$, lift $(1,\mathrm{OrderedSwap.shift}(s))$ to the ambient group and call it $a$. Then $t=a w.\mathrm{rep}=w.\mathrm{rep}\, a$ is connected exactly when `wordComponent` belongs to `plus`. An ambient element equals $t$ exactly when its split matrix is the pinned type D matrix for an axis permutation corresponding to the relabeled signed blocks and residual bit $\det(s)$. This follows by using that bit in `MixedPinnedShiftStatement`.

The result computes the sign of the displayed representative. Realizing a dual normalizer element by these coordinates, passing to the quotient of occurrence vectors, handling grouped reducible GL parameters, and comparing normalized operators are separate questions.
