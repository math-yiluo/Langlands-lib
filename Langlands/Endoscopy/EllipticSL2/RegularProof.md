# Commutants and simultaneous diagonalization of norm-one matrices

`Langlands.Endoscopy.EllipticSL2.regular` proves [RegularStatement](Regular.md).
We use the [matrix embedding](Matrix.md) of T. Kaletha, *Lectures on the
Stable Trace Formula with Emphasis on SL₂*, §2.2, pp. 52–54, equation
(2.2.1) on p. 53, and the change of basis of Example 3.37 on p. 74
(`singapore-endoscopy-beyond-2024`, PDF pp. 65–67 and 87, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).
The commutant calculation extends the field description there to arbitrary
commutative coefficient rings by cancelling a unit.

## The first row determines the commutant

Write $A=R[\eta]/(\eta^2-d)$ for `Extension d`. Let $z=a+b\eta$ be a
norm-one unit and assume $b\in R^\times$. For
$M=\left(\begin{smallmatrix}p&q\\r&s\end{smallmatrix}\right)$, the first row of
$M M_d(z)=M_d(z) M$ gives

$$
 pa+qdb=ap+br,\qquad pb+qa=aq+bs.
$$

Cancelling $b$ gives $r=dq$ and $s=p$. Thus $M=M_d(p+q\eta)$.
The first row recovers the parameter uniquely by `matrix_injective`.
Conversely the algebra homomorphism `matrix d` sends commuting elements
of $A$ to commuting matrices. This proves `commute_embed_val_iff`.

If $M$ is invertible, its determinant is a unit. By `det_matrix` and
`norm_eq` this determinant is the quadratic norm of $p+q\eta$.
`QuadraticAlgebra.isUnit_iff_norm_isUnit` therefore gives a unit of $A$,
unique because a unit is determined by its value. This gives
`commute_toGL_embed_iff`, with the converse again by commutativity in $A$.
For $M\in\mathrm{SL}_2(R)$, apply this result to its image in
$\mathrm{GL}_2(R)$. Its determinant is one, so the parameter lies in the
kernel of the norm on units. The resulting element of `Torus d` is unique
by `embed_injective`, and all elements of this group commute. This proves
`commute_embed_iff`.

## A common eigenbasis

For every norm-one unit, the identity $z\bar z=N(z)=1$ in $A$ gives
$z^{-1}=\bar z=a-b\eta$ (`torus_inv_eq_star`). After mapping entries into
$A$, `embed_eigenvectors` checks the following identity for any $c\in A$
by expanding both coordinates of each matrix entry using $\eta^2=d$.

$$
 M_d(z)\begin{pmatrix}1&c\\ \eta&-\eta c\end{pmatrix}
 =\begin{pmatrix}1&c\\ \eta&-\eta c\end{pmatrix}
   \begin{pmatrix}z&0\\0&z^{-1}\end{pmatrix}.
$$

Now let $R=F$ be a characteristic-zero field with $d$ nonsquare. Then
$A$ is a field and $\eta\ne0$ because its imaginary coordinate is one.
Choose $c=(-2\eta)^{-1}$. The matrix of columns above has determinant
$(-2\eta)c=1$ and defines $g\in\mathrm{SL}_2(A)$. Multiplication on the
left by $g^{-1}$ proves `exists_diagonalizer`. The same $g$ works for
all $z$, including $b=0$.

Comparing coordinates, $z=z^{-1}$ is equivalent to $b=-b$, hence to
$b=0$ in characteristic zero (`im_ne_zero_iff_ne_inv`). Finally the
algebra homomorphism sends $z-x$ to $M_d(z)-xI$ for $x\in F$. Thus

$$
 \det(M_d(z)-xI)=N(z-x).
$$

By `QuadraticAlgebra.norm_eq_zero_iff_eq_zero` this vanishes only if
$z=x$, which forces $b=0$. This proves `det_embed_sub_scalar_ne_zero`
and rules out every ground-field eigenvalue when $b\ne0$.
