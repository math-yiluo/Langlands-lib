# The norm-one matrix embedding for SL₂

For a characteristic-zero field $F$, choose a nonsquare $d$ and put
$E=F[\eta]$ with $\eta^2=d$. The group $E^1$ of norm-one elements is
the group of rational points of the elliptic torus used by T. Kaletha,
*Lectures on the Stable Trace Formula with Emphasis on SL₂*, §2.2,
printed pp. 52–54, especially (2.2.1) on p. 53, and Example 3.37 on p. 74
(`singapore-endoscopy-beyond-2024`, PDF pp. 65–67 and 87, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

In `Langlands.Endoscopy.EllipticSL2`, `Extension d` is Mathlib's
`QuadraticAlgebra F d 0`. The nonsquare hypothesis gives this algebra a
field structure. `Torus d` is the kernel on units of `Algebra.norm F`.
For $z=a+\eta b$ the algebra homomorphism `matrix d` has value

$$
 M_d(z)=\begin{pmatrix}a&b\\db&a\end{pmatrix}.
$$

This choice puts $b$ at the upper right as in (2.2.1). Transposing it
can change the rational conjugacy class, as discussed on p. 54.
The first row recovers both coordinates (`matrix_injective`).
`norm_eq` identifies the determinant of multiplication with the
quadratic norm by `QuadraticAlgebra.det_toLinearMap_eq_norm`.
`det_matrix` computes $\det M_d(z)=a^2-db^2=N_{E/F}(z)$.
Restricting to the kernel gives the group homomorphism `embed d` into
$\mathrm{SL}_2(F)$, injective by `embed_injective`.

The formulas and their proofs use only a commutative coefficient ring
$R$ and $d\in R$. For a ring map $f:R\to S$, `mapExtension` applies $f$
to both coordinates, `norm_mapExtension` proves compatibility with the
norm, and `mapTorus` restricts the induced map on units. `embed_map`
identifies its matrix with the entrywise image of the original matrix.
This gives the same formula over test algebras, including those where $d$
becomes a square. The notation `Torus` for the kernel on units makes no
claim about smoothness for arbitrary $R,d$. The module constructs point
maps and does not identify the scheme centralizer or compute transfer factors.
