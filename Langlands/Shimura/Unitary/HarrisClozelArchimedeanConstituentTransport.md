# Transport of a common archimedean constituent

`exists_isometric_constituent_equiv_comp` applies the equivalence of irreducible
constituents of one factor of an irreducible unitary representation of a
commuting product. An ambient isometry implementing a twist carries an
infinite constituent to a second closed irreducible constituent in the same
Hilbert space. Composing with an ordinary intertwining isometry from the image
back to the original constituent gives the required twisted isometry on the
constituent itself.

`commonIsometricConstituent_of_equiv_comp` transports a common model to the
infinite division group through the chart. The model is the closed carrier of
the given constituent, with its action pulled back through the chart and its
inherited complete Hilbert norm. Closed irreducibility follows by mapping a
closed invariant subspace of the model into the original constituent.
The original transfer supplies one isometric embedding. The twisted isometry,
the original embedding, and the equivalence on the global pullback give the
second one. The covariance identity uses compatibility of the inclusion of
the infinite group with the two group automorphisms.
