# Conjugation by the prescribed split torus element

`Langlands.Endoscopy.SplitBC.splitRegular` proves
[`SplitRegularStatement`](SplitRegularStatement.md) over any field $F$ of
characteristic zero. It uses the pinned matrix groups from Appendix A.3,
pp. 140–141 of [AGIKMS](https://arxiv.org/abs/2410.13504v3) and the
negative simple vectors and diagonal entries in Appendix D.5, p. 191
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

Write $X_i$ and $Y_i$ for the positive and negative simple vectors.
The adjacent position and its antidiagonal reflection are distinct
except at the last symplectic root, where $X_i$ is a single matrix unit.
Since $\operatorname{tr}(E_{rc}X_i^t)=(X_i)_{rc}$, each nonzero entry
of $X_i$ contributes its square, one, to $\operatorname{tr}(X_i X_i^t)$.
Thus $c_i=\operatorname{tr}(X_iY_i)$ is two away from the final root and
one at the final symplectic root. At the final odd orthogonal root,
$X_n$ has two entries and $Y_n=2X_n^t$, so $c_n=4$.

With one-based indices, `regularScale` gives $t_i=2^{n-i}$ for
$\mathrm{Sp}_{2n}$ and $t_i=2^{n+2-i}$ for $\mathrm{SO}_{2n+1}$.
At $i<n$ the quotient $t_i/t_{i+1}$ is two. The final symplectic
character gives $t_n^2=1$, and the final odd orthogonal character gives
$t_n=4$. Thus $\alpha_i(t)=c_i$ for each simple root.

Let $D$ be `diagonal b t`. The theorem
[`torusStatement`](../Classical/SplitBCTorusProof.md) places $D$ in the
classical group, and $t$ witnesses membership in its rational torus.
Applying [`diagonal_semiconj_rootVector`](../Classical/SplitBCConjugationProof.md)
to $t^{-1}$ and multiplying on the right by $D$ gives
$$D^{-1}X_iD=\alpha_i(t)^{-1}X_i.$$
Transposition reverses the factors and fixes both diagonal matrices.
Multiplying by the scalar relating $Y_i$ to $X_i^t$ therefore gives
$DY_iD^{-1}=c_i^{-1}Y_i$. Summing yields the required conjugation
$$D\left(\sum_i Y_i\right)D^{-1}=\sum_i c_i^{-1}Y_i.$$
At rank zero the same construction gives two empty sums.
