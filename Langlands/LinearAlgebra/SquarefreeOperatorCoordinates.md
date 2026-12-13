# Scalar coordinates for a squarefree operator

`SquarefreeOperatorCoordinates` concerns a linear operator $T$ on a
finite-dimensional vector space $V$ over a field $K$. If its minimal
polynomial is squarefree, there are finite extensions $L_i/K$, positive
integers $d_i$ and an isomorphism
$$V\simeq_K\prod_i L_i^{d_i}$$
under which $T$ acts by multiplication by $x_i$ on factor $i$. The tuple $x$
generates the full product of fields as a $K$-algebra and satisfies exactly
the polynomial relations of $T$ over $K$.

This form of the decomposition records the ambient coordinates used for
centralizer restriction in Kazhdan–Patterson, *Towards a generalized Shimura
correspondence* (1986), Theorem 5.2, p. 212. The generation property permits
integral interpolation for a torsion operator of invertible exponent.

## Proof

For an injective representation of a product of fields,
`exists_productField_coordinates` uses the spaces `productFieldSummand`
cut out by the coordinate idempotents. The projections are mutually orthogonal
and sum to the identity, so summing the vectors in these spaces inverts the
projection map. Injectivity makes every summand nonzero. Taking a basis over
each corresponding field gives the scalar action formula.

`squarefreeOperatorCoordinates` applies this result to the algebra obtained by
adjoining a root of the minimal polynomial. Evaluation at $T$ embeds the
algebra in the endomorphism ring by minimal polynomial divisibility. The
algebra is finite-dimensional and reduced by squarefreeness, so the Artinian
ring decomposition identifies it with the product of its residue fields.
The image of the distinguished root generates this product, and injectivity
identifies the vanishing polynomials.
