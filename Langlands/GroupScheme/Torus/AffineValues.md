# Coordinate values and descent of coefficients

Fix an affine group scheme $G$ over $R$ and $x\in G(A)$. The set
`AffineCoordinates.values G x` is the image in $A$ of the algebra map
corresponding to $x$ in the chosen affine presentation.
`AffineValuesStatement` makes four assertions.

1. The same set is obtained by evaluating all global regular functions
   using the canonical map from $G$ to the spectrum of its global sections.
2. An $R$-algebra map $f:A\to D$ sends this set onto the set of values of
   the induced point in $G(D)$.
3. For an injective $R$-algebra map $C\to A$, the point lifts to $G(C)$
   exactly when all values lie in the image of $C$.
4. Given $R\to S\to A$ and an $S$-subalgebra $B$ of $A$, the values of
   $x$ lie in $B$ exactly when the values of the corresponding point of
   $G_S(A)$ lie in $B$.

These are consequences of affine representability and the universal property
of base change. They allow a bound expressed by membership in a ring of
sequences to be transported between affine presentations, including after
passing to a splitting field.
