# Realizing a CM type on the Lie algebra

The theorem `complexModel` constructs a complex abelian scheme $B$ of
relative dimension $|\Phi|$ with an action $a$ of $\mathcal O_L$. For every
$x\in\mathcal O_L$, its Lie endomorphism has characteristic polynomial
$$
  \prod_{\sigma\in\Phi} (X-\sigma(x)).
$$

Use the exponential system `ComplexHomAlgebraicity.system`. The algebraization
part of `complexRiemann` applies to the lattice and Riemann form of
`Langlands.AbelianScheme.CMType.Lattice`. It gives $B$ and a complex linear
isomorphism $e$ taking the diagonal lattice onto the period lattice of $B$.
Composing $e$ with the exponential coordinates identifies the coordinate space
of the type with the algebraic Lie space. Comparison with the coordinates of
`analyticExponential` gives the relative dimension by equality of dimensions
of isomorphic vector spaces.

Multiplication by the diagonal vector of $x$ takes the lattice vector of $y$
to that of $xy$. Conjugating by $e$ thus gives a period-preserving linear map,
which lifts to an algebraic endomorphism by full faithfulness in
`complexRiemann`. The differential in exponential coordinates is an injective
ring homomorphism by additivity of `lieMap`, functoriality and uniqueness of
homomorphisms with given differential. Consequently `liftAction` assembles
these lifts into a ring action. The Lie characteristic polynomial is unchanged
by both coordinate changes. In the initial coordinates the matrix is diagonal,
so its characteristic polynomial has the displayed factorization.
