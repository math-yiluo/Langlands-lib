# Changing excess by a smooth Gram matrix construction

`gramLift b g` gives a determinant-one Hermitian matrix with excess $b^2r$ for any real $b$, where $r$ is the excess of $x=\mathrm{project}(g)$. This construction derives a representative for the radial profile of `KPArchRadialTransfer` from the trace and determinant of a two-by-two Gram matrix, as in `KPArchCartan`. It works over either archimedean field.

Let $H=xx^*$, so $\det H=1$ and $\mathrm{tr}(H)=r+2$. Set

$$v=\frac{b}{\sqrt{r+4}},\qquad u=\frac{\sqrt{b^2r+4}-v(r+2)}2,\qquad Y=uI+vH.$$

The proof expands the determinant of $Y$ as $u^2+uv(r+2)+v^2$ and simplifies it to one using $v^2(r+4)=b^2$. This permits bundling $Y$ as an invertible matrix. Since $Y=Y^*$, the trace of $YY^*$ is $(\mathrm{tr}\,Y)^2-2\det Y=b^2r+2$. Subtracting two gives `excess_gramLift`.

`smooth_excess` follows by summing squared norms of entries. Both radicands in $u,v$ are strictly positive on $r\ge 0$. The proof of `smooth_gramLift` composes the smooth coefficient functions on that domain with a smooth real multiplier $b(g)$ and the normalized excess. The matrix operations are smooth since the adjoint is real-linear and continuous, and the units embed as an open subset of the matrix space. The construction is smooth even at $r=0$.
