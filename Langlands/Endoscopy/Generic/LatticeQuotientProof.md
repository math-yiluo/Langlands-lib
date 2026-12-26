# Reduction of a compact chart modulo doubling

`latticeQuotient` proves `LatticeQuotientStatement`. First work on one
axis $X$ with compact open additive subgroup $A$. Multiplication by two is
a linear automorphism. Its image $2A$ is open in $X$ and is contained in
$A$, so $A/2A$ is both compact and discrete, hence finite. Pulling additive
Haar measure back along the inclusion of $A$ gives

$$|A/2A|\mu(2A)=\mu(A).$$

The change of variables by the inverse of doubling in
`map_linearEquiv_addHaar` gives $\mu(2A)=m^{\dim_F X}\mu(A)$ from the
determinant $2^{\dim_F X}$. Cancel the positive finite mass of $A$.
Apply the same construction to $B$ on $Y$.

Write $Z=(2A\times 2B)\times C=D(L)$. Apply `twistedLattice` to get
$J,K$, their Haar volume ratio and the fixed point and twisted product
inclusions. By `TwistedLattice.shrink` the scaled lattice lies in the
chart source for large $n$, so $g=e(t_n x_g)$ defines a unique $x_g\in L$
for each $g\in J$. The estimate `TwistedLattice.error` with open subgroup
$Z$ yields $x_{gh}-x_g-x_h\in Z$ after cancellation of $t_n$.
Consequently the first two coordinates of $x_g$ modulo $2A,2B$ give a
homomorphism to $R\times S=(A/2A)\times(B/2B)$, written multiplicatively.
Its kernel consists of the $g$ with $x_g\in Z$, precisely $K$. Choosing
representatives on the two axes and setting the third coordinate to zero
gives surjectivity. Setting one of the two representatives to zero also
gives the pure lifts. Finally

$$|R|^2\delta=(|A/2A|m^{\dim_F X})^2m^d=m^d.$$
