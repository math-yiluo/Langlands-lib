# Splitting a rational hyperbolic plane

Let $P$ be `diagonalPair` over a finite dimensional rational division
algebra $D$ with involution $\theta$, with all coefficients symmetric
units. If there is a nonzero isotropic vector, `exists_hyperbolic_splitting`
gives a rational linear equivalence carrying `extendedFramePair` to $P$.
The diagonal block of the extended form has symmetric unit coefficients
and exactly two fewer coordinates than $P$. Its index type may be empty.

The construction follows from the separation lemmas for the two pairings
and `IsRegularDiagonalSubspace.exists_diagonal`. Given a nonzero isotropic
$u$, separation and right scaling give $y$ with $P(u,y)=1$. Take
$t=P(y,y)/2$. Then $t+\theta(t)=P(y,y)$, so $v=y-ut$ satisfies
$P(u,v)=1$ and $P(v,v)=0$.

The projection onto their common orthogonal complement sends
$z$ to $z-vP(u,z)-uP(v,z)$. As this preserves pairing with every vector
of the complement, projecting a dual vector proves regularity there.
Diagonalize the complement with a map $f$ and use `adjoinHyperbolicColumns` to add the two columns,
sending $(x,a,b)$ to $f(x)+ua+vb$. Expanding the pairing gives exactly the
diagonal block and the hyperbolic cross terms. Separation for the extended
pairing gives injectivity and the projection formula gives surjectivity.
Comparing rational dimensions and cancelling the positive dimension of $D$
yields the coordinate count.
