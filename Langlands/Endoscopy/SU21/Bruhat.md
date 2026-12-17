# The open-cell substitution for the special unitary group

`Langlands.Endoscopy.SU21.BruhatStatement F E` states the algebra on
printed p. 61 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §2.7, proof of Proposition 2.7.4. The PDF is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The bars in the torus factor and the second substitution follow
`2410.13504.tex` in `agikms-2410-13504-v3`, lines 4320–4367.

Use the separable quadratic extension in characteristic zero and the
[centered coordinates](Coordinates.md). For $x\in E^\times$ and $y\in E_0$
write $a=x\bar x/2+y$ (`pivotUnit`). By `pivot_ne_zero`, $a\ne0$.
The first part of the statement requires
\[
 w^{-1}n(x,y)w^{-1}=B w^{-1} n(-x/a,-y/(a\bar a)),\qquad
 B=\begin{pmatrix}
 1/\bar a&-x/a&1\\0&\bar a/a&-\bar x\\0&0&a
 \end{pmatrix}.
\]
The statement asserts that the displayed last argument is already skew,
using `skewPart` to type it, and exhibits $B$ as $m(1/\bar a)n(b,c)$ for
some $b,c$. The latter lets the normalized induction law apply directly.

Put $z=1+y$ (`shiftUnit`), which cannot vanish since $z+\bar z=2$.
Write $S(x,y)=x\bar x y/2$ (`scaleLine`), again skew. The two substitutions
in the source send the original pair to $(X,S(X,y))$, where
$X=-2/\overline{xz}$ (`substUnit`). For $A=X\bar X/2+S(X,y)$ the remaining
clauses require
\[
 1/\bar A=x\bar x z/2,\qquad -X/A=x,\qquad
 -S(X,y)/(A\bar A)=-S(x,y).
\]
The first expression on the right is `finalTorus`. These formulas follow
formally by substituting $A=X\bar X z/2$ into the Bruhat coordinates.
The statement concerns group elements and coordinates. The absolute
Jacobian factors and convergence are separate analytic questions.
