# The two split completions of the even orthogonal flag

`Langlands.Endoscopy.EvenOrthogonal.flagStatement` proves
[`FlagStatement`](EvenOrthogonalStatement.md) for every characteristic-zero
field $F$, $m\ge 0$ and $d\in F^\times$. The proof uses the rational
coordinates of [EvenOrthogonal](EvenOrthogonal.md). Write a vector as
$(u,x,y,v)$ with $u,v\in F^m$ and $x,y\in F$. Its pairing with a second
vector is

$$u\cdot v'+v\cdot u'+2(xx'-d yy').$$

The reference for the split conventions is Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §A.3, pp. 140–141
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The middle swap of p. 141 exchanges $x+ry$ and $x-ry$ when $r^2=d$.
In rational coordinates this is the reflection $y\mapsto-y$. The argument
below derives the flag assertions directly. Here `borel` means the common
flag stabilizer in SO. The comparison to upper triangular matrices in
split coordinates belongs to `SourceStatement`.

## The common flag and the reflection

For $k\le m$, the first $k$ left coordinate vectors are an injectively
indexed subfamily of the coordinate basis, so their span has dimension
$k$. By induction on the span, all its vectors have $v=0$ and $x=y=0$.
The pairing therefore vanishes on the span, and the reflection fixes it
pointwise. In the full isometry group each flag stabilizer contains both
$\epsilon$ and $\epsilon^{-1}$. Cancelling these factors on the left and
right shows that conjugation by $\epsilon$ preserves membership in the
intersection of the stabilizers inside SO in both directions.

Write $U$ for the last common space. Every vector with $v=0$ and $x=y=0$
belongs to $U$ by expansion in the left coordinate vectors. Thus
`mem_completion` characterizes $U+F(0,r,1,0)$ by $v=0$ and $x=ry$.
Indeed, subtracting $y(0,r,1,0)$ leaves a vector in $U$. The new generator
lies outside $U$, giving dimension $m+1$. For $r^2=d$, substitution makes
the pairing vanish. Equality with the completion for $-r$ would give
$r=-r$ on the new generator, impossible since $2\ne 0$ and $d\ne 0$.
Reflection interchanges the two coordinate conditions and is involutive,
so the image is exactly the other completion.

## Why SO fixes each completion

`stabilizes_completion` assumes $gU=U$ and the special isometry condition.
For $g$ in `borel` these hold by definition. For a vector with $v=0$,
pair its image with each left basis
vector. Each such basis vector is the image under $g$ of an element of
$U$, so every pairing vanishes. This proves preservation of $v=0$.

Order the coordinates in blocks $u,(x,y),v$ using `orderEquiv`. The two
preserved subspaces make the matrix block upper triangular. Denote its
diagonal blocks by $L,C,R$. Pairing the images of the left and right basis
vectors gives $L^tR=I$ (`outer_blocks`). Simultaneous reindexing preserves
the determinant, so two applications of the block determinant formula give

$$1=\det g=\det L\det C\det R=\det C.$$

Write $C=\left(\begin{smallmatrix}a&b\\c&e\end{smallmatrix}\right)$.
The images of the middle basis vectors have $v=0$, so their left
coordinates contribute nothing to their pairings. Pair the first with
itself and with the second, then cancel $2$. Together with the determinant
calculation the equations are

$$ae-bc=1,\qquad a^2-dc^2=1,\qquad ab-dce=0.$$

Taking the linear combinations of these equations with coefficients
$(a,-e,c)$ and $(dc,-b,a)$ gives $e=a$ and $b=dc$. Consequently
$C(r,1)^t=(a+cr)(r,1)^t$. The image of the added generator belongs to the
same completion, as does the image of $U$. Inclusion gives equality by
finite dimensionality and injectivity (`mem_siegelParabolic_of_le`). This
also covers $m=0$, when the outer blocks have size zero.
