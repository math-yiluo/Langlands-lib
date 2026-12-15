# The split binary special orthogonal group

`Langlands.Endoscopy.EvenOrthogonal.binary` proves
[`BinaryStatement`](EvenOrthogonalStatement.md) for every field $F$ of
characteristic zero, every $d\in F^\times$ and every $r\in F$ with $r^2=d$.
It gives an isomorphism from $F^\times$ to `special 0 d` whose split matrix at
$t$ is $\operatorname{diag}(t,t^{-1})$. The action of $-1$ on this group
corresponds to inversion.

The antidiagonal form and the exchange of the middle coordinates come from
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §A.3,
pp. 140–141 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The argument below derives the binary specialization directly in the
[rational model](EvenOrthogonal.md). It uses the two matrix coordinates
alone and requires no root vectors.

## Recovering the matrix from the first column

Write $A=\left(\begin{smallmatrix}a&b\\ c&e\end{smallmatrix}\right)$ for
the matrix of a special isometry. `binary_det` reindexes the two coordinates
by `Fin 2`, and `binary_mem` compares the linear and matrix determinants.
Using the pairing $2(xx'-dyy')$ on the first basis vector with itself and
with the second basis vector, `binary_columns` obtains

$$a^2-dc^2=1,\qquad ab-dce=0,\qquad ae-bc=1,$$

where the last equality comes from the determinant. Multiplying the second
identity by $a$ and adding $dc$ times the third gives $b(a^2-dc^2)=dc$.
Multiplying the third by $a$ and adding $c$ times the second gives
$e(a^2-dc^2)=a$. Thus $b=dc$ and $e=a$, even if $a=0$.
Conversely `binary_realize` turns
$A(a,c)=\left(\begin{smallmatrix}a&dc\\ c&a\end{smallmatrix}\right)$
into a linear equivalence when $a^2-dc^2=1$. Its determinant is one and
expanding the pairing shows that the matrix scales it by $a^2-dc^2$.

## The parameter and the component action

The proof constructs the character $\chi(A)=a+rc$ with inverse value
$a-rc$, since their product is $a^2-dc^2$. Matrix multiplication gives
$\chi(AA')=(a+rc)(a'+rc')$. The two values recover the first column
because $2r\ne0$, so $\chi$ is injective. For surjectivity take

$$a=\frac{t+t^{-1}}{2},\qquad c=\frac{t-t^{-1}}{2r}.$$

Then $a\pm rc=t^{\pm1}$ and the norm equation follows by multiplication.
The desired equivalence is the inverse of the resulting multiplicative
bijection.

For $C=\left(\begin{smallmatrix}1&r\\1&-r\end{smallmatrix}\right)$,
`binary_split` checks $CA(a,c)=\operatorname{diag}(a+rc,a-rc)C$ entrywise.
As $\det C=-2r\ne0$, right multiplication by $C^{-1}$ gives the asserted
`sourceMatrix`. Finally `binary_act` computes conjugation by the reflection
$(x,y)\mapsto(x,-y)$. It fixes the first basis vector, so conjugation sends
the first column to $(a,-c)^t$. Its character is $a-rc=\chi(A)^{-1}$,
which proves the action identity by injectivity.
