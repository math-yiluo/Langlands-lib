# Determinant classes over the full adele ring

Let $F$ be a number field, $d\in F$ a nonsquare and $E=F(\eta)$ with
$\eta^2=d$. For a norm-one element $z=a+b\eta$ with $b\ne0$ write
$$
 \gamma = \begin{pmatrix}a&b\\ db&a\end{pmatrix},\qquad
 A=\mathbb A_F,\quad B=A[\eta]/(\eta^2-d),\quad
 \bar A=A\otimes_F\bar F .
$$
The coordinates are those of [the matrix embedding](../../../Endoscopy/EllipticSL2/Matrix.md).
`Transports γ δ g` means $g\gamma g^{-1}=\delta$ with $g$ in the general
linear group. In Labesse–Langlands §2, p. 729 the conjugate is
$h^{-1}\gamma h$, so $h=g^{-1}$. The determinants represent the same
class since a scalar $t\in A^\times$ has norm $t^2$ in $B$.

`AdelicTraceStatement` asks for three assertions.

1. The $\mathrm{SL}_2(A)$ matrices conjugate to $\gamma$ in
   $\mathrm{SL}_2(\bar A)$ are exactly those of trace $2a$.
2. These matrices form a single $\mathrm{GL}_2(A)$ orbit.
3. On this trace fibre, $\delta\mapsto [\det g]$ for **every** transporter
   $g$ is a surjection onto $A^\times/N_{B/A}(B^\times)$ whose fibres are
   precisely the $\mathrm{SL}_2(A)$ conjugacy classes. Here $N$ is the
   determinant of multiplication in the quadratic algebra over the full
   adele ring.

This is a matrix version of the adelic index in Labesse–Langlands §5,
pp. 755–757, with determinant subgroup $\{1\}$. It uses the geometric
condition of Kottwitz §6.1. The quotient precedes passage to principal
idèles. Identification with the quotient by the field extension's idèle
norm and the obstruction to a rational representative are separate steps.

## Derivation

For $\delta$ of trace $2a$, let $X=(\delta-aI)/b$. Then
$X=\left(\begin{smallmatrix}u&v\\w&-u\end{smallmatrix}\right)$ and
$X^2=dI$. The columns $Xy,y$ give a transporter if their determinant
is a unit. At $y=e_1,e_2,e_1+e_2$ the determinants are $-w,v,2u+v-w$.
At every place at least one is nonzero, and at almost all finite places
at least one is a local unit, since $u^2+vw=d$ and $2,d$ are units
there. Choosing among these three vectors place by place gives adelic
columns with idelic determinant. Over $\bar A$ the quadratic algebra
splits, so a commuting matrix can absorb any determinant. Conversely,
trace descends along $A\hookrightarrow\bar A$. The determinant quotient
comes from the commutant $B^\times$, as in the
[rational parametrization](../../../Endoscopy/EllipticSL2/Conjugacy.md).

## Sources

* J.-P. Labesse and R. P. Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`, SHA-256
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §2, p. 729 and §5, (5.7)–(5.8) on p. 755 and the two norm quotients
  on p. 757.
* R. E. Kottwitz, *Stable trace formula. Elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`, SHA-256
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §6.1, p. 381 and §9.6, (9.6.5), p. 395.
