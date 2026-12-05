# The automorphy factor of the negative-line ball

Write an \((r+1)\times(r+1)\) complex matrix in blocks of sizes \(r\) and
\(1\) as \(a=\begin{pmatrix}A&b\\ c&d\end{pmatrix}\). For \(z\in\mathbb C^r\)
the column \(a\,(z,1)\) has last entry \(j(a,z)=cz+d\) (`ballDenom`). Where
this is nonzero, the Library's fractional map `harrisBallCoordinates` sends
\((a,z)\) to \(a\cdot z=(Az+b)/(cz+d)\). `harrisBallCoordinates_eq` and
`mulVec_ballColumn` record that \(a\,(z,1)=j(a,z)\,(a\cdot z,1)\).

## Factors and cocycle identities

The matrix factor is \(J(a,z)=A-(a\cdot z)\,c\) (`ballFactor`). It describes
how \(a\) acts on tangent columns \((w,0)\): `ballFactor_mulVec` writes the
first \(r\) entries of \(a\,(w,0)\) as \(J(a,z)w\) plus a multiple of
\(a\cdot z\). With \(y=a\cdot z\), and assuming \(j(a,z)\ne0\) and
\(j(b,y)\ne0\),

- `ballDenom_mul`: \(j(ba,z)=j(b,y)\,j(a,z)\);
- `ballFactor_mul`: \(J(ba,z)=J(b,y)\,J(a,z)\).

`ballLevi P c` is the block-diagonal matrix with blocks \(P\) and \(c\).
`ballLevi_mul` and `ballLevi_one` show that it is multiplicative. The
block-diagonal factor `ballLeviFactor a z` is `ballLevi (J(a,z)) (j(a,z))`.
`ballLeviFactor_mul` is its cocycle identity, under the two nonvanishing
hypotheses above. `offDiag_eq_zero_of_commute` shows that a matrix commuting
with the signature matrix `signatureMatrix (r+1) r` is block diagonal.
`ballLeviFactor_zero_of_commute` then shows that its factor at the origin is
the matrix itself.

## Derivative and determinant

`hasFDerivAt_harrisBallCoordinates` computes the complex derivative of
\(w\mapsto a\cdot w\) at a point \(z\) with \(j(a,z)\ne0\): it is
\(j(a,z)^{-1}J(a,z)\), as a \(\mathbb C\)-linear map. The proof
differentiates \(w\mapsto a\,(w,1)\), which is affine, and then the quotient
by its last entry.

`det_ballFactor_mul_ballDenom` proves \(\det J(a,z)\cdot j(a,z)=\det a\)
under the hypothesis \(j(a,z)\ne0\). The hypothesis matters because the
fractional map is defined by a total division in Lean: for the coordinate
swap at \(z=0\) one has \(j=0\) while the determinant is \(-1\). Put
\(y=a\cdot z\) and let `ballUnipotent u` be the unipotent matrix with last
column \((u,1)\); it has determinant one (`det_ballUnipotent`). The proof
studies \(M=U(-y)\,a\,U(z)\), where \(U\) is `ballUnipotent`. Right
multiplication by \(U(z)\) changes only the last column, which becomes
\(a\,(z,1)=j(a,z)\,(y,1)\). Left multiplication by \(U(-y)\) subtracts
\(y_i\) times the last row from row \(i\) and leaves the last row fixed.
So \(M\) is block lower triangular, with block rows \((J(a,z),\,0)\) and
\((c,\,j(a,z))\). Expanding \(\det M\) along the last column gives
\(\det J(a,z)\cdot j(a,z)\), and \(\det M=\det a\) because both unipotent
factors have determinant one.

## Matrices preserving the signature form

`harrisBallNormSq z` is \(|z|^2=\sum_i|z_i|^2\), and `mem_harrisNegativeBallSet_iff`
identifies the Library's ball `harrisNegativeBallSet r` with \(|z|^2<1\).
In `HarrisUnitaryBallCechCover`, `harrisBallDenominator g z` is `ballDenom` of the
distinguished matrix of a group point \(g\). This file works with arbitrary
matrices, as the cocycle identities and the derivative need.
`harrisColumnPairing_apply` expands the Library's pairing as
\(\langle x,y\rangle=\sum_{i<r}\bar x_iy_i-\bar x_ry_r\), so that
\(\langle(z,1),(z,1)\rangle=|z|^2-1\) (`harrisColumnPairing_ballColumn`).
Assume \(a^*Ja=J\) for the signature matrix \(J\). Then:

- `harrisColumnPairing_mulVec`: \(a\) preserves the pairing;
- `ballDenom_ne_zero`: \(j(a,z)\ne0\) when \(|z|<1\). Otherwise the
  column \(a\,(z,1)\) has last entry zero, hence nonnegative square, while
  its square equals that of \((z,1)\), which is \(|z|^2-1<0\);
- `one_sub_ballNormSq_harrisBallCoordinates`: if \(j(a,z)\ne0\), then
  \(1-|a\cdot z|^2=(1-|z|^2)/|j(a,z)|^2\), comparing the squares of
  \(a\,(z,1)=j(a,z)\,(a\cdot z,1)\) and of \((z,1)\). On the open ball
  the hypothesis holds by `ballDenom_ne_zero`;
- `normSq_det_eq_one`: \(|\det a|^2=1\), from
  \(\overline{\det a}\,\det J\,\det a=\det J\).

## The reflection section

Put \(h(z)=\sqrt{1-|z|^2}\) (`ballHeight`) and \(v=(z,1+h)\)
(`ballReflectionColumn`). `ballReflection z` is the Hermitian reflection
\(1-2\,v\,v^*J/\langle v,v\rangle\). `harrisBallSectionMatrices_self` shows,
by unfolding the definitions, that it is the distinguished component of the
Library's section `harrisBallSectionMatrices`. For \(|z|<1\) the file
computes its four blocks (`ballReflection_castSucc_castSucc`,
`ballReflection_castSucc_last`, `ballReflection_last_castSucc`,
`ballReflection_last_last`) and proves `ballReflection_mul_self`: the
reflection is an involution.

The reflection exchanges the origin and \(z\):
`harrisBallCoordinates_ballReflection_zero` and
`harrisBallCoordinates_ballReflection_self`, with scalar factors
\(j=-1/h\) at the origin and \(j=-h\) at \(z\)
(`ballDenom_ballReflection_zero`, `ballDenom_ballReflection_self`). The
block-diagonal factors are

- `ballLeviFactor_ballReflection_zero`:
  \(\bigl(1-(1+h)^{-1}zz^*,\ -1/h\bigr)\) at the origin;
- `ballLeviFactor_ballReflection_self`:
  \(\bigl(1+(h(1+h))^{-1}zz^*,\ -h\bigr)\) at \(z\).

By the cocycle identity and the involution property they are inverse to each
other (`ballLeviFactor_ballReflection_self_mul_zero`,
`ballLeviFactor_ballReflection_zero_mul_self`).

## Provenance

The computations are elementary and derived here. The factor
\(J(a,z)\), \(j(a,z)\) is the automorphy factor of the classical
realization of the holomorphic discrete series of \(U(r,1)\) on the unit
ball, which is the use the file is written for.
