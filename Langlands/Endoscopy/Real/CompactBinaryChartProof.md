# The circle chart of a real anisotropic binary form

`Langlands.Endoscopy.Real.compactBinaryChart` proves
[`CompactBinaryChartStatement`](CompactBinaryChartStatement.md). For $d\in\mathbb R^\times$
and $r\in\mathbb R$ with $r^2=-d$, there is a unique topological group
isomorphism from the circle to the special orthogonal group of $2(x^2-dy^2)$
that acts by complex multiplication in the coordinate $C(x,y)=x+iry$.

This is a calculation in the [binary plane of the rational model](../Classical/EvenOrthogonal.md)
for the real even special orthogonal groups considered by Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Appendix E.1, pp. 195–197
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The proof concerns the real group itself and uses no packet classification.

## Transporting rotations

Since $d$ is a unit, $r\ne 0$. Thus `coordEquiv` has inverse
$z\mapsto(\operatorname{Re}z,\operatorname{Im}z/r)$ for either choice of $r$.
The identity `pairing_coord` gives

$$
B(v,w)=2\operatorname{Re}\big(C(v)\overline{C(w)}\big).
$$

For $t=a+ib$ on the circle, `turn` transports Mathlib's `rotation t` by $C$.
Its action $T_t(v)=C^{-1}(tC(v))$ has matrix

$$
\begin{pmatrix} a&-rb\\ b/r&a\end{pmatrix}.
$$

In the pairing formula the extra factor is $t\bar t=1$. Moreover,
`LinearEquiv.det_conj` and `linearEquiv_det_rotation` give $\det T_t=1$.
The equation $C(T_t v)=tC(v)$ proves multiplicativity by associativity
and injectivity of $C$. The first standard basis vector $e_1$ represents
$1$, so `first_column` gives $C(T_t e_1)=t$ and proves injectivity in $t$.

## Recovering every special isometry

Given a special isometry $g$, `turn_surjective` uses `coordinate_norm` to
obtain $\lVert C(gv)\rVert=\lVert C(v)\rVert$ from $B(gv,gv)=B(v,v)$.
Thus $CgC^{-1}$ is a real-linear isometry of $\mathbb C$ with determinant one.
By Mathlib's `linear_isometry_complex` it acts either by $z\mapsto tz$ or
by $z\mapsto t\bar z$. The second map has determinant $-1$ by
`Complex.linearEquiv_det_conjLIE` and multiplicativity of the determinant.
This leaves the rotation, hence $g=T_t$. The resulting multiplicative
equivalence is `turnEquiv`.

## The matrix topology

The [real group topology](RealOuterPacketStatement.md) comes from `realFullGL`.
For each basis vector $e_j$, the column $C^{-1}(tC(e_j))$ depends continuously
on $t$ since $C^{-1}$ is a linear map on a finite-dimensional real space.
`continuous_turn` applies `Units.continuous_iff` to check the matrix and its
inverse. The latter is the same continuous matrix function at $t^{-1}$.
In the other direction `continuous_turn_symm` reads the first column of $g$
continuously and applies $C$. The formula $C(T_t e_1)=t$ and surjectivity
identify this map with the inverse chart. Finally `IsRotation.unique`
gives uniqueness from the action on all vectors.
