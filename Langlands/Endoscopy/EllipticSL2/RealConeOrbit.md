# The two real Jordan orbits at each central trace

This calculation identifies the geometric orbits in the singular integral
`Cone.eval` of `RealCone`. Take \(x,\varepsilon\in\{1,-1\}\). For
\(\delta=\left(\begin{smallmatrix}a&b\\ c&d\end{smallmatrix}\right)\)
in \(\mathrm{SL}_2(\mathbb R)\), `isConj_iff_trace_sign` gives
\[
\delta\sim \operatorname{jordan}(x,\varepsilon)=
\begin{pmatrix}x&\varepsilon\\0&x\end{pmatrix}
\quad\Longleftrightarrow\quad a+d=2x,\quad \varepsilon(b-c)>0.
\]
Conjugation here is by a real determinant-one matrix. If its first
column is \((u,w)\), `conjugate` computes the resulting entries as
\((x-\varepsilon uw,\varepsilon u^2,-\varepsilon w^2,x+\varepsilon uw)\).
The column is nonzero. Conversely, the determinant and trace equations give
\((\varepsilon b)(-\varepsilon c)=(x-a)^2\). The two factors have positive
sum. Taking a square root of a positive factor and solving for the other
coordinate gives \(u,w\) with these squares and product
\(\varepsilon(x-a)\). Complete the column to a matrix of determinant one.

`orbit_eq` identifies this class with the image of the punctured plane
under `point`. The inverse coordinates are \((a-x,(b+c)/2)\). Their radius
is \(\varepsilon(b-c)/2\) by the same matrix equations and the strict sign.
The origin gives the scalar matrix, and has Lebesgue measure zero.
Thus `ae_isConj` gives membership in the specified orbit almost everywhere
in the integration coordinates. This computation fixes no quotient Haar
measure.
