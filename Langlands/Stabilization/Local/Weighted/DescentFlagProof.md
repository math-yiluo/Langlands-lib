# Volume and index calculation for a flag

`descentFlagLaws` proves `DescentFlagLaws` by making the volume comparison
in Mœglin–Waldspurger, vol. 1, II.1.7(5) explicit. The letters for split
components are as in `DescentFlagStatement`: $G\subseteq L\subseteq
K\subseteq R$, $G\subseteq P\subseteq M\subseteq R$ and $P\subseteq K$, all
subspaces of a finite-dimensional real inner product space. The proof
imports `descentD_ne_zero_iff` and `descentGeometryLaws` from
`DescentGeometryProof`.

## Euclidean factors

`descentD_ne_zero_iff` says that $d^G_R(M,L)\ne 0$ exactly when
$M\cap L=G$ and $M+L=R$. Applied to the first factor $d^P_R(M,K)$, it
shows that this factor vanishes unless $M\cap K=P$; this is the case
$M\cap K\ne P$ of `descentD_flag`.

Assume $M\cap K=P$. Then $P\cap L=M\cap L$, since $L\subseteq K$, and the
modular law gives $P+L=(M+L)\cap K$. Hence the two intermediate factors
are both nonzero exactly when the total factor $d^G_R(M,L)$ is nonzero.

- If $d^G_R(M,L)\ne 0$, then $M\cap L=G$ and $M+L=R$. Since $L\subseteq K$,
  we have $M+K=R$. Also $P\cap L=G$ and $P+L=R\cap K=K$, so both
  intermediate factors are nonzero.
- Conversely, suppose both intermediate factors are nonzero. The first,
  $d^P_R(M,K)$, gives $M+K=R$. The second, $d^G_K(P,L)$, gives $P\cap L=G$
  and $P+L=K$. Thus $M\cap L=G$ and, since $P\subseteq M$,
  $M+L=M+(P+L)=M+K=R$. This proves $d^G_R(M,L)\ne 0$.

So when the total factor vanishes the product vanishes, and it remains
to treat the case where all three factors are nonzero. This is
`factor_nonzero`. Put
$$
 U=R\cap M^\perp,\qquad W=R\cap K^\perp,\qquad V=K\cap L^\perp,
$$
and take the Gram volume of the concatenation of the standard orthonormal
bases of $U$, $W$ and $V$. The definition `measureFactor` makes each
coefficient the Gram volume of two such concatenated bases, once the
dimension condition holds, and a nonzero coefficient satisfies it
(`factor_dim`).

First group the last two families. Since $W\perp V$, their concatenation
is an orthonormal family in $X=R\cap L^\perp$, and the dimensions of $W$
and $V$ add up to that of $X$; so it is an orthonormal basis of $X$.
`gramVolume_orthogonal_split` then uses `gramVolume_sum_eq_measureFactor`
to identify the total Gram volume with $d^G_R(M,L)$.

Regroup the families by reindexing the sum type (`gramVolume_assoc`). Now
the first two families lie in $Y=R\cap P^\perp$, and their Gram volume is
$d^P_R(M,K)$. Since this is nonzero, they are linearly independent, and
their number is the dimension of $Y$. By
`gramVolume_sumElim_sub_starProjection` the total volume is $d^P_R(M,K)$
times the Gram volume of the vectors $v-\mathrm{pr}_Y v$, that is, of the
orthogonal projections onto $Y^\perp$ of the vectors $v$ of the third
family. For $v$ in $K$ (`project_relative`) this projection is the
orthogonal projection onto $P$, and so is the projection onto
$(K\cap P^\perp)^\perp$. By `gramVolume_join_orthogonalProjection`,
applied to the standard orthonormal basis of $K\cap P^\perp$, the
remaining volume is the Gram volume of that basis followed by the basis
of $V=K\cap L^\perp$, which is $d^G_K(P,L)$. Comparing the two groupings
gives $d^P_R(M,K)\,d^G_K(P,L)=d^G_R(M,L)$.

## Stable factors

Write $[B:A]$ for the relative index `A.relIndex B`, the index of
$A\cap B$ in $B$. The last part of `descentGeometryLaws` writes each of
the three coefficients $e$ as the corresponding $d$ divided by such an
index, so the product of the two intermediate coefficients is
$d^P_R(M,K)\,d^G_K(P,L)$ divided by $[Z_M\cap Z_K:Z_P]\,[Z_P\cap
Z_L:Z_G]$, and the Euclidean identity rewrites the numerator.

- If $M\cap K\ne P$, both sides are $0$.
- If $M\cap K=P$ and $d^G_K(P,L)=0$, the Euclidean identity gives
  $d^G_R(M,L)=0$, and both sides are $0$.
- If $M\cap K=P$ and $d^G_K(P,L)\ne 0$, the hypothesis gives
  $Z_K=Z_P Z_L$. In the commutative group the modular law gives
  $Z_M\cap Z_P Z_L=Z_P(Z_M\cap Z_L)$, since $Z_P\subseteq Z_M$, and
  `Subgroup.relIndex_sup_left` turns $[Z_M\cap Z_K:Z_P]$ into
  $[Z_M\cap Z_L:Z_P]$ (`center_flag`). By
  `Subgroup.relIndex_inf_mul_relIndex`, with $Z_G\subseteq Z_P\subseteq
  Z_M$, the product $[Z_P\cap Z_L:Z_G]\,[Z_M\cap Z_L:Z_P]$ is
  $[Z_M\cap Z_L:Z_G]$, the index in $e^G_R(M,L)$. The two denominators
  agree, and the stable identity follows.
