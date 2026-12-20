# Coefficient spaces for the spectral curve

For the linear group of rank $n$, Ngô, *Le lemme fondamental pour les
algèbres de Lie* (2010), §4.4.1, p. 59, gives the coefficient space as the
direct sum of the spaces of sections of $D^{\otimes j}$ for $1\le j\le n$.
The normalization problem of §5.1, pp. 90–91, uses the spectral curves
over this space.

`SpectralPresentationStatement` isolates the coordinate identification
needed before twisting. Over any scheme $Y$ and for a list of positive
weights, use `Spectral.dilation` on relative affine space. The statement
asks for a weighted linearization by copies of the structure sheaf, each
of rank one, with a common finite étale splitting cover. For every test
scheme the section in each coordinate must recover `Spectral.points`
under the canonical isomorphism identifying the pullback of the
structure sheaf with the structure sheaf. This formulation comes from
the diagonal scalar action on coordinate tuples.

`SpectralPresentationStatement.hasSplitPresentation` assumes this
statement and applies the weighted twist formula to the weights
`i.val + 1`. It gives a split presentation of `Spectral.coefficientBundle D n`
for any line bundle $D$. Under the additional `SectionSpaceStatement`,
`SpectralPresentationStatement.sectionSpace` then applies the result for
split presentations to a proper scheme over a field. It obtains a finite
dimensional affine space representing the functor of sections on all
test schemes. This supplies the base before restricting to the
generically étale locus in `LinearSpectralStrataStatement`.
