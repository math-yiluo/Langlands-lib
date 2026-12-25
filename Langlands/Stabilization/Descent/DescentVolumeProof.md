# Proof of the determinant comparison

`descentVolume` proves `DescentVolumeStatement` by applying the transpose of
the factorization in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VI.6.10, printed p. 724, (9)–(10). Put $Z=R\cap L$,
$B=M\cap R^\perp$, $C=L^\perp$, and $U=M\cap Z^\perp$.

`Volume.factor_ne_zero` proves the nonvanishing of each descent coefficient.
When $A+L=M$ the descent projection from $M\cap L^\perp$ to $A\cap G^\perp$
is injective by `Endoscopy.Weighted.WeightProjection.descentProjection_injective`
(module `Langlands.Endoscopy.Weighted.WeightProjectionProof`), provided
$G\le A,L$. The equality $G=A\cap L$ makes the dimensions equal by the
rank formula for sums of subspaces. Now `GMFamily.dDescent_ne_zero_iff`
applies. Use this argument with $(A,Z)$ in $M$ and with $(R,L)$ in $E$.

Take orthonormal bases of $B,C$ and project all vectors into $M$. They land in
$U$ because the original vectors are orthogonal to $Z\le M$. The first basis
is fixed. `GMFamily.gramVolume_join_orthogonalProjection` removes this basis by
projecting the remaining vectors orthogonally to $B$. For each $c\in C$ the
result is $\operatorname{pr}_R c$, since
$\operatorname{pr}_M c-\operatorname{pr}_R c\in B$ and
$\operatorname{pr}_R c\perp B$. Applying the same Gram volume formula to the
bases of $R^\perp,C$ in the local factor shows that the new family in $U$
has volume $\mathrm{dDescent}(R,Z,E,L)$.

This volume is nonzero, hence the family is independent. The dimension formula
for $R+L=E$ gives $\dim B+\dim C=\dim U$, so the family is a basis, including
when $U=0$. By `GMFamily.dDescent_mul_gramVolume`, projection to $A\cap G^\perp$
scales its volume by $\mathrm{dDescent}(A,G,M,Z)$. Since $A\le M$, the initial
projection to $M$ has no effect on this final projection. This gives the columns
in `descentPairVolume` and proves the formula and nonvanishing.
