# Normalized Jacquet restriction and the two endpoint projections

The ordinary symmetric Jacquet selection of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.3 before Lemma C.3.1, prescribes a representation on either side of the middle block. This module proves the comparison with successive endpoint deletions for a positive middle rank.

Let $E$ be a finite extension of $\mathbb Q_p$, $G_i=\mathrm{GL}_i(E)$, and $d,m>0$. Write $r_{a,b}$ for normalized Jacquet restriction to the ordered Levi of ranks $a,b$. Given a continuous involution $\sigma$ of $E$ over a subfield and an irreducible admissible complex representation $\tau$ of $G_d$, let $\tau'$ be its conjugate dual. For a finite-length class $x$ in rank $(d+m)+d$, project the normalized three-block restriction onto $\tau\boxtimes\tau'$ on the two outer factors. This gives the same class on $G_m$ as

$$
\operatorname{pr}^{\rm right}_{\tau'}\, r_{m,d}\,
\operatorname{pr}^{\rm left}_{\tau}\, r_{d,m+d}(x),
$$

where the right side uses the canonical rank identification. If $\tau$ and $\tau'$ realize the last and base cuspidal data of a segment $\Delta$, `pairedLoss_positive` identifies the inclusion of this class in the graded group with `pairedLoss` applied to the inclusion of $x$. This formula uses a unitary additive character and the binary product exactness and graded induction ring laws required by the deletion operators.

For the proof, `refined_tensor_class` uses `refinedJacquetExternalIso` and cancels inverse changes of acting group. This computes refined restriction on a tensor of any finite number of blocks as the tensor of the individual restrictions. In ranks $d,m+d$, `splitTensorIso` replaces the first, one-block restriction by the original representation via `singleBlockJacquetEquiv`. The comparison first splits the indexed tensor into two factors by `Shahidi.pairSplit`, then applies the equivariant map on the first factor and the identity on the other. The resulting intertwining equation follows on pure tensors and extends by additivity. Hence `nestedJacquet_tensor` sends $X\boxtimes Y$ for simple admissible factors to `attach` of $X$ and $r_{m,d}(Y)$ in outer-pair coordinates.

By `cut_ext` it suffices to compute on such tensors. The result of `project_attach` vanishes unless $X$ is equivalent to $\tau$, in which case it is the right projection onto $\tau'$. This agrees with `leftProjection_tensor` followed by restriction and right projection. Thus `project_nested` holds on all virtual classes with multiplicities. Finally `nestedJacquet_eq` relates this computation to three-block restriction. The two projection formulas `dualDeletion_jacquet` and `supportDeletion_jacquet`, together with invariance of the graded inclusion under rank transport, give the stated formula for `pairedLoss`.
