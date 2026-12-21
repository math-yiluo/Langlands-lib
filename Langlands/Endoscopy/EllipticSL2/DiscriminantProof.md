# The signed moving determinant and the elliptic discriminant in SL₂

`Langlands.Endoscopy.EllipticSL2.discriminant` proves
[`DiscriminantStatement`](Discriminant.md). For a matrix $\delta$ in
$\mathrm{SL}_2(F)$ over a field of characteristic zero, put
$D=4-\operatorname{tr}(\delta)^2$. When $D\ne 0$, the determinant of
$1-\operatorname{Ad}(\delta)$ on the Lie algebra modulo its kernel is $D$.
The calculation takes place over $F$ and applies equally to split and
nonsplit regular elements.

## The differential in three coordinates

Write $p$ for the section corresponding to $\delta$ under
[`rationalMatrix`](Models.md). In `lieMatrix_differential`,
`Lie.targetMapLinear_innerIso` identifies the differential of conjugation
by $p$ with the adjoint action of its constant point on the base field.
This point equals `GaloisPointComparison.rationalCoeffEquiv F (group F) p`
since pullback along the identity on the base leaves the section unchanged.
Thus `SpecialLinear.FinSucc.lieMatrix_adjoint` identifies the action on
tangent matrices with $Y\mapsto\delta Y\delta^{-1}$.

The [dual-number coordinates](../../GroupScheme/SpecialLinearTorus.md)
`SpecialLinear.lieMatrix` are injective and have image all trace-zero
matrices. Hence `lieCoordinates` gives a linear equivalence with $F^3$ by
sending $\left(\begin{smallmatrix}x&y\\z&-x\end{smallmatrix}\right)$
to $(x,y,z)$. For $\delta=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$,
`entries_conjugate` multiplies out the conjugation and obtains the matrix

$$
M=\begin{pmatrix}
ad+bc&-ac&bd\\
-2ab&a^2&-b^2\\
2cd&-c^2&d^2
\end{pmatrix}.
$$

Consequently `coordinates_displacement` transports the Lie endomorphism
$B=1-\operatorname{Ad}(\delta)$ to $I-M$.

## The simple zero root and the quotient

Set $s=a+d$ and $m=ad-bc$. With $u=t-1$, expansion of the three-by-three
determinant in `charpoly_displacement` gives

$$
\det(tI-(I-M))=u^3+(s^2-m)u^2+m(s^2-m)u+m^3.
$$

Putting $m=1$ yields $t(t^2-Dt+D)$. Since $F$ is infinite, the equality at
every $t\in F$ gives a polynomial identity. Characteristic polynomials are
invariant under the coordinate equivalence, so $\chi_B(X)=Xq(X)$ with
$q(X)=X^2-DX+D$.

In `movingDet_of_simple_zero`, let $W=\ker B$ and let $\bar B$ denote the
endomorphism induced by $B$ on the quotient. This is precisely the map
whose determinant defines [`movingDet`](../SimultaneousTransfer/AlgebraicOrbit.md).
The restriction of $B$ to $W$ is zero. The invariant-subspace factorization
`FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ` gives

$$
Xq(X)=X^{\dim W}\chi_{\bar B}(X).
$$

The vanishing constant term of $\chi_B$ gives $\det B=0$, so $\dim W\ge 1$.
Cancel one $X$. Since $q(0)=D\ne0$, no further factor $X$ can remain on
the right. Thus $\dim W=1$ and $\chi_{\bar B}=q$. The quotient has dimension
two, so $\det\bar B=(-1)^2q(0)=D$. This proves `signedDiscriminant_eq`.

## The absolute factor on the trace fibre

Now take a nonarchimedean local field $F$ of characteristic zero, a nonsquare
$d\in F$, and a norm-one element $z=a+b\eta$ with $\eta^2=d$ and $b\ne0$.
For any $\delta$ of the same trace as [the embedded point](Matrix.md),
`trace_sq_sub_four` uses the embedding's determinant $a^2-db^2=1$ to give

$$
\operatorname{tr}(\delta)^2-4=(2a)^2-4=4db^2=(2b)^2d.
$$

This is nonzero because $d\ne0$, $b\ne0$ and $2\ne0$ in $F$. For the
[residue-normalized absolute value](../../LocalField/ResidueNormalization.md)
$v$, symmetry under subtraction removes the sign of $D$. Multiplicativity
and $v(2b)\ge0$ then give

$$
\sqrt{v(D)}=\sqrt{v(\operatorname{tr}(\delta)^2-4)}
=v(2b)\sqrt{v(d)}>0.
$$

The theorem includes these real values in $\mathbb C$. The factor $v(2)$
remains part of the formula in residue characteristic two.

This is the positive root contribution $\Delta_{\mathrm{IV}}$ in T. Kaletha,
*Lectures on the Stable Trace Formula with Emphasis on SL₂*, §3.5 part (5),
p. 69 and Example 3.37, pp. 74–75 (`singapore-endoscopy-beyond-2024`, PDF
pp. 82 and 87–88, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).
In the example $z-\bar z=2b\eta$, whose square is the ground-field element
above. The proof computes its absolute value through this square and treats
only the discriminant contribution to transfer.
