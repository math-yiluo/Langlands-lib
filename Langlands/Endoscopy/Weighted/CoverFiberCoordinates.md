# Coordinates on a finite étale fibre

`CoverProduct.fiberCoordinates` works over a ring $R$ with a coefficient algebra $k$. Suppose $f:X\to Y$ is finite étale, $t$ is a section of $Y$, and a section $x_0$ of $X$ maps to $t$ after extension to $k$. Pulling $f$ back along $t$ gives a finite étale scheme $P$ over $R$. Finiteness gives an affine presentation and the spectrum criterion for étaleness shows its algebra is formally étale.

The equivalence `fiberSections` followed by the affine presentation identifies lifts of $t$ with algebra maps to $R$. The point of $P$ over $k$ is constructed from the restriction of $x_0$ and the structure map. By naturality of the affine coordinates, equality with this point after extension to $k$ is equivalent to equality of the two maps into the pullback. Their projections to the base already coincide. Their projections to $X$ agree precisely when the section and $x_0$ agree over $k$.
