# Successive relative determinants and the finite Levi descent sum

`Langlands.Endoscopy.Weighted.leviRegrouping` proves
[`LeviRegroupingStatement`](LeviRegrouping.md). The proof identifies the
coefficient of each pair of indices before summing. This makes the formula
valid even when some of the addition maps have zero determinant.

## Projecting away two orthogonal summands

Write $m(U,W;Z)$ for `measureFactor U W Z`, $P_W$ for orthogonal projection
onto $W$, and $v(b)$ for the Gram volume of a family $b$. When
$\dim U+\dim W=\dim Z$, `projected_volume` gives, for any basis $b$ of $U$,

$$
 v(P_{W^\perp} b)=m(U,W;Z)\,v(b).
$$

Indeed, append an orthonormal basis of $W$ to $b$. Its own Gram volume
is one, so [the two-basis volume formula](../../LinearAlgebra/GMFamilySplittingMeasures.md)
gives the right hand side. Swap the two blocks by `RootRestriction.gramVolume_sum_swap`
and apply [`gramVolume_join_orthogonalProjection`](../../LinearAlgebra/GMFamilyDescentVolume.md)
to get the left hand side. This argument permits dependence after projection.

For $V\subseteq W\subseteq Z$ and $U\subseteq Z$, put

$$
 A=(U+V)\cap V^\perp,\qquad B=W\cap V^\perp,\qquad C=Z\cap V^\perp.
$$

The splitting $W=V\oplus B$ is orthogonal. In `project_twice`,
$P_{W^\perp}x$ belongs to $B^\perp$ and
$P_{V^\perp}x-P_{W^\perp}x=P_W x-P_V x$ belongs to $B$. Uniqueness of
orthogonal projection gives $P_{B^\perp}P_{V^\perp}x=P_{W^\perp}x$.

`relativeFactor` proves

$$
 m(U,V;U+V)\,m(A,B;C)=m(U,W;Z).
$$

If $U\cap V\ne 0$, then $U\cap W\ne 0$ and `measureFactor_ne_zero_iff`
forces the first factor and the right hand side to vanish. Otherwise
$\dim A=\dim U$. Subtracting $\dim V$ from the dimensions of $W$ and $Z$
shows that $\dim A+\dim B=\dim C$ exactly when $\dim U+\dim W=\dim Z$.
If these equalities fail, both the second factor and the right hand side
vanish by definition.

In the remaining case take the standard orthonormal basis $b$ of $U$.
The first factor is nonzero, so the projected family $a=P_{V^\perp}b$
has nonzero volume $m(U,V;U+V)v(b)$. Its cardinality is $\dim A$, hence
it is a basis of $A$ by `projected_basis_volume`, including when $A=0$.
Apply `projected_volume` to $a,B,C$ and use `project_twice` to obtain

$$
 m(A,B;C)\,m(U,V;U+V)\,v(b)=v(P_{W^\perp}b)=m(U,W;Z)\,v(b).
$$

Only $v(b)$ is cancelled.

## The intermediate Levi

Let $M$ be the bottom index, $F_X$ the flat of $X$, and
$U_X=F_M\cap F_X^\perp$ its [relative space](LeviSplitting.md).
Since $F_X\subseteq F_M$, one recovers $F_X=U_X^\perp\cap F_M$.
Injectivity of the flat map gives `LeviSpaces.relative_injective`.
Taking orthogonal complements inside $F_M$ in the hypothesis
$F_{L\vee B}=F_L\cap F_B$ gives `LeviSpaces.relative_sup`, namely
$U_{L\vee B}=U_L+U_B$. Also $U_M=0$, so `dFrom_bot` recovers $d$.

`LeviSpaces.d_mul_dFrom` proves the termwise identity

$$
 d_M^R(L,B)\,d_B^H(R,T)
 =\mathbf 1_{B\le T,\ R=L\vee B}\,d_M^H(L,T).
$$

If $B\nleq T$, the second factor vanishes. A nonzero first factor forces
$U_R=U_L+U_B$ by `d_ne_zero_iff`, hence $R=L\vee B$. For this index
and $B\le T$, failure of $L,T\le H$ makes both $d_B^H(R,T)$ and
$d_M^H(L,T)$ zero. Otherwise apply `relativeFactor` to
$(U_L,U_B,U_T,U_H)$. Together these calculations give `successiveFactors`.

## The finite sum

`descentSum` expands `inducedCoefficient` for each $R\le H$. In a term
with $d_M^R(L,B)\ne0$ use the supplied descent equality for $f_R$.
A zero coefficient permits the same replacement after multiplication,
without assuming that row. The termwise identity now gives the summand

$$
 \mathbf 1_{B\le T,\ R=L\vee B}\,d_M^H(L,T)c_B J_{B,T}.
$$

Exchange the finite sums to sum first over $R\le H$ at fixed $B,T$.
When $B\le T$ and $d_M^H(L,T)\ne0$, one has $L,T\le H$ and thus
$L\vee B\le H$. Exactly this index survives the indicator. In all other
cases the sum over $R$ vanishes. Factoring out the coefficient yields

$$
 \sum_{R\le H} c_L^R f_R
 =\sum_T d_M^H(L,T)\sum_{B\le T} c_B J_{B,T}.
$$

## Source and scope

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), II.1.7, pp. 199–201, especially (5)–(8),
`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
Here $B,T,H$ represent their $R',L',G$. The join hypothesis supplies the
flat intersection used on p. 201. The proof isolates the finite part of
the invariant-integral argument preceding the limits on that page.
For the weighted hyperspecial formula II.4.1 (1), p. 301, the descent rows
and passage to limits require separate analytic arguments.
