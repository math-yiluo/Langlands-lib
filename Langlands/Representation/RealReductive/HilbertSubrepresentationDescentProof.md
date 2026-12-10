# Temperedness and characters of Hilbert subrepresentations

`Langlands.RealReductive.hilbertSubrepresentationDescent` proves
`HilbertSubrepresentationDescentStatement`. An equivariant isometry restricts
to a compact-group intertwiner. An orbit span maps to the span of the image
orbit, so the intertwiner carries \(K\)-finite vectors to \(K\)-finite vectors.
The isometry preserves inner products, and equivariance identifies the
matrix coefficients of those vectors with the corresponding ambient
coefficients. The zero-group unitarity and the \(L^p\) conditions follow.

For the group center, equivariance and linearity identify the images of the
central action and of scalar multiplication. Injectivity gives equality in
the domain.

For the infinitesimal character, applying the continuous linear isometry to
the difference quotients shows that the derivative along each real Lie
algebra element commutes with the isometry. Induction on words gives the same
identity for iterated derivatives, which sends smooth vectors to smooth
vectors. Together with the compact-group calculation, this yields an
injective linear map on the Harish-Chandra spaces. The map intertwines the
derived actions on real generators, and tensor induction extends the
identity to the complexified Lie algebra. The theorem
`envelopingAction_intertwine` extends it to the enveloping algebra, after
which injectivity transfers the scalar action of its center.

The use of Harish-Chandra modules of closed Hilbert summands is the one in
Wallach, *Real Reductive Groups I* (1988), proof of Theorem 3.4.11, printed
p. 86. Source `wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
