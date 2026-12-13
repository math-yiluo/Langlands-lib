# Character parameters on conjugate components

`SimilitudeModel.componentParameter` records the graph of a torus character on elements whose diagonal orders vanish off a component and its conjugate. Its arguments are the two rows of orders and the character value. Changing the chosen component to its conjugate exchanges the rows.

For unramified characters these relations determine the character. The proof restricts the coefficient units of a diagonal to a conjugate pair and uses the identity elsewhere. It splits off such factors by induction on a finite support. Any remaining element of order zero is in the level, so the value there is one.

At two distinct conjugate components one can prescribe an arbitrary first row $x$ and joint multiplier order $b$. Start with a constant diagonal built from a uniformizer power on the first component. Its product with its conjugate is scalar. Multiplication by a lattice point of multiplier one adjusts the first row to $x$ and gives the second row $b-x$ in reverse order. Character values depend only on these orders. The resulting homomorphism on the free abelian group of $(b,x)$ is a monomial in the values on the standard basis. This proves `componentParameter_paired` and supplies the paired parameters used to order a stable orbit in the argument for Labesse (1990), Proposition 9.
