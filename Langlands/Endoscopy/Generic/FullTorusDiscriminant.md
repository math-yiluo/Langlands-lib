# Fixed space versus full torus in the discriminant

`FullTorusDiscriminantStatement` compares the determinant conventions of
[TwistedUnitIntegral](../Weighted/TwistedUnitIntegral.md) and
[WhittakerProductStatement](../Tempered/WhittakerProductStatement.md).
The linear calculation is motivated by the signed tangent action, whose
square acts by conjugation by the twisted norm. For a norm with toral
centralizer, its Lie centralizer supplies the full torus subspace.

Let $A$ be a linear automorphism of a finite-dimensional space $W$ over
a nonarchimedean local field $K$ of characteristic zero. Write
$H=\ker(1-A)$ and $T=\ker(1-A^2)$, the latter called `squareFixed`.
`FullTorusMatrix A L` asks for coordinates on $W/T$ in which the
endomorphism $A-1$ has the supplied `LieQuotient` matrix $M$. By the
definition of `LieQuotient`, $\det M\ne0$. Put $d=\dim T-\dim H$ and
$r=\dim(W/T)$, the cardinality of the matrix index type. Then
$$
 \det(1-A\mid W/H)=2^d(-1)^r\det M.
$$
In fact $1-A$ acts by two on $T/H$ and by the negative of $M$ in the
supplied quotient coordinates. For the residue normalized absolute value
$|\cdot|_K$, the twisted square-root discriminant is positive and equals,
after complex coercion,
$$
 \sqrt{|2|_K^d}\, L.\mathrm{root}.
$$
Here $L.\mathrm{root}=\sqrt{|\det M|_K}$ is nonzero. The dimension
difference can be zero. The calculation requires no diagonalization of $A$.
