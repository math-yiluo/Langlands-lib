# Dilation degrees and orbit dimension

`DegreeSumStatement` is a linear algebra criterion for the dimension identity in `Tempered.TracePowerSlicesStatement`. Let $V$ be finite dimensional over a field $F$ of characteristic zero. Let $T$ preserve a nondegenerate bilinear form $\beta$ and satisfy $4B(Ty,Tz)=B(y,z)$ for an alternating form $B$. Suppose $(v_j)$ is a basis of the radical $S=\ker B$ and $Tv_j=2^{2k_j}v_j$ for natural numbers $k_j$. Then
$$
\dim_F(V/S)=\sum_j 2k_j.
$$
The degrees may repeat and may include zero.

The criterion comes from the determinant calculation underlying `RadicalModulusStatement`. The map $2\bar T$ preserves the nondegenerate form induced by $B$ on $V/S$, while $T$ preserves $\beta$ on $V$. Both determinants therefore have square one. Factoring the full determinant along $S$ compares the dimension of the quotient with the sum of the exponents on $S$. For a commutator form paired with an invariant trace, these exponents arise from weighted powers of a nilpotent under conjugation taking it to four times itself. The statement concerns only the two forms and the endomorphism. It does not assert the existence of a conjugating element or a power basis.
