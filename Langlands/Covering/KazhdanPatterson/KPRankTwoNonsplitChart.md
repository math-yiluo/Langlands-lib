# A chart for nonsplit orbits in rank two

The module constructs coordinates for the conjugacy classes in [nonsplit transfer](KPRankTwoNonsplitTransfer.md). Write $q=(a,d)$ for the half trace and quarter discriminant. For $a^2-d\ne0$, `companion` represents the matrix $M(q)$ below. For $z=(t,v)\in F\times F^\times$, `rep` gives $R(z)$.

$$
 M(q)=\begin{pmatrix}a&1\\d&a\end{pmatrix},\qquad
 R(z)=\begin{pmatrix}v^{-1}&0\\t&1\end{pmatrix}.
$$

`asGL` and `unit` use the identity as a default outside the invertible locus. `val_orbit` computes `mat` by multiplication,

$$
 R(z)^{-1}M(q)R(z)=
 \begin{pmatrix}a+tv&v\\d/v-t^2v&a-tv\end{pmatrix}.
$$

For a matrix $x$ with parameters $q$, the determinant identity gives $d=(x_{00}-a)^2+x_{01}x_{10}$. If $d$ is nonsquare, then $x_{01}\ne0$. Taking $v=x_{01}$ and $t=(x_{00}-a)/v$ recovers $x$ by the displayed formula (`orbit_coord`). In particular the entire fiber is one orbit.

`chart` sends a left coset of the centralizer of $M(q)$ to `coord` of its conjugate of $M(q)$. The inverse takes the coset of $R(z)$. The matrix identity and the centralizer relation give the inverse laws. Continuity follows from continuity of the entries, inversion off zero and the quotient topology. The choice of $t$ makes rescaling the upper right entry particularly simple when passing to powers.
