# Upper coordinates from a split model

`UpperRootModel pin M` identifies the split binary special linear group
over \(K\) with \(G_K\). The torus isomorphism must respect the torus
inclusion and carry the ordered root \((0,1)\) and its coroot to a
specified simple root and coroot of `pin`. On points, the group
isomorphism must recover the split matrix under the given representation
\(M\). These requirements involve the based root datum. The normalization
of the root vector is chosen separately, as in the description of a
splitting in Langlands–Shelstad, *On the definition of transfer factors*,
§2.1.

`equivariant_of_square` transports the torus conjugation identity through
a commuting square of isomorphisms. For each test scheme it pulls back
the torus point by the inverse isomorphism and composes the identity with
the ambient isomorphism. `UpperRootModel.diagonal` computes the coroot
matrix via the square and `rationalMatrix_corootChar`.

In characteristic zero, `UpperRootModel.coordinates` constructs a new
pinning and `UpperRootCoordinates` for each \(t\in F^\times\). Apply
`scaledRoot` with parameters \(t\) and \(t^{-1}\) mapped to \(K\),
transport both maps and use `normalizeUpperCoordinates` on their values
at \(1\) and \(-1\), respectively. This yields the upper right entry
\(t\) and the lower left entry \(-t^{-1}\) required by the Tits
representative.
