# The adjoint quotient in pullback charts

The unique triple of isomorphisms in `KostantBaseChangeCharts` intertwines
the structure maps of the adjoint quotient. For each identity one may
restrict to framed tests by `EtaleRightTorsor.hom_ext`. Naturality of
`overPoints` commutes restriction with the isomorphisms. Write the resulting
points in split coordinates. Multiplication, the adjoint action, the
characteristic map and the section then agree by the corresponding frame
identities and functoriality of restriction.

For the two open loci use the analogous test for equality of opens,
`EtaleRightTorsor.opens_ext`. An étale cover providing frames is jointly
surjective on points. In each frame `twistedRegularOrbit` and
`regularSemisimple_frame` reduce both inverse images to the same split
ones. Reassociation of the structural morphism of a test has the identity
as its underlying scheme morphism.
