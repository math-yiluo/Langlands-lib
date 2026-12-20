# Determinants for successive Levi descent

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.7, pp. 199–201, use (5) to compare two ways of indexing a
sum over Levi spaces. Here $M$ is the bottom Levi, $H$ the ambient one,
$B$ denotes their $R'$ and $T$ their $L'$. The determinant calculation
uses only Euclidean flats and applies to arbitrary scalars satisfying the
indicated descent rows. The lemma in II.1.7 concerns invariant integrals.
For weighted integrals of the hyperspecial unit in II.4.1 (1), p. 301,
the corresponding equisingular rows and limiting argument are separate
mathematical inputs.

## Relative determinants

Use `LeviSpaces` and `d` from `LeviSplitting`. Write $U_A$ for the
orthogonal complement of the flat of $A$ inside the flat of $M$. For
$B\le R,T\le H$ the relative spaces based at $B$ are obtained by
intersecting $U_R,U_T,U_H$ with $U_B^\perp$. Their addition determinant
in absolute value is `dFrom B H R T`, denoted $d_B^H(R,T)$. It vanishes
outside these inclusions or when addition fails to be an isomorphism.

`RelativeFactorStatement` is the underlying linear algebra. For $V\le W$
and $U,W\le Z$, the volume factor of $U,W$ in $Z$ is the product of
that of $U,V$ in $U+V$ and that of $(U+V)\cap V^\perp,W\cap V^\perp$
in $Z\cap V^\perp$. Indeed one can split an orthonormal basis of $W$
along $V$ and project the remaining columns off $V$. A dependence among
$U,V$ makes both sides vanish.

Assume joins of indices correspond to intersections of flats.
`SuccessiveFactorsStatement` identifies `dFrom` at the bottom with `d`
and asserts

$$
 d_M^R(L,B) d_B^H(R,T)=
 \mathbf 1_{B\le T,\ R=L\vee B}\ d_M^H(L,T).
$$

The first factor forces $U_R=U_L+U_B$ whenever it is nonzero. This
explains the unique possible intermediate index in (5), including the
cases where one relative space has dimension zero.

## Regrouping

For finitely many indices set
$c_L^R=\sum_B d_M^R(L,B)c_B$ (`inducedCoefficient`). Suppose that for
$R\le H$ and $d_M^R(L,B)\ne0$ one has
$f_R=\sum_T d_B^H(R,T)J_{B,T}$. Then `DescentSumStatement` gives

$$
 \sum_{R\le H} c_L^R f_R =
 \sum_T d_M^H(L,T)\sum_{B\le T} c_B J_{B,T}.
$$

This finite identity retains the separate coefficient of each $B$.
It does not require continuity in any deformation parameter.
