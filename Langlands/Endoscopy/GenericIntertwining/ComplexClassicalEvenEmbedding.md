# Tempered embedding in the even complex principal series

`evenTemperedEmbedding` proves `EvenTemperedEmbeddingStatement` for every
\(m\), every choice of the Borel and Haar data on the zero group, and any
universe for the Hilbert space. The proof also works for the plane.

The subgroup is connected by `evenSO_connectedSpace`, hence of inner type.
`even_isMinimal_of_isCuspidal` gives minimality of every cuspidal pair.
Distinct labels make the chosen Borel pair minimal and its Levi abelian,
so its zero Levi is abelian as well. Consequently `temperedCharacterEmbedding`
gives an isometric intertwiner into normalized induction from a unitary
zero Levi character and an imaginary split functional for this Borel.

To apply `exists_unitary_flag_data`, use the continuous torus parametrization
`evenBorelTorus`. Surjectivity follows from `evenBorelTorus_entry`. The chosen
rows give back the torus entries, and the product on these rows is precisely
`evenInducing`. The diagonal entries of a split element are real because it is
fixed by conjugate transpose. The resulting unitary tuple recovers both the
character and the functional, which is `evenExponent` with the factor of two
from the complex norm. Substitution identifies the induced representation with
`evenPrincipalSeries` and retains the intertwining isometry.

`evenTemperedPresentation_of_irreducible` assumes
`EvenPrincipalSeriesIrreducibleStatement m`. Under this hypothesis the image of
the isometry is a nonzero closed invariant subspace of an irreducible
representation. Surjectivity therefore promotes the isometry to the unitary
equivalence required in `EvenTemperedPresentationStatement`.
