# The Weyl action after twisting by a line bundle

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5, pp. 60–62,
uses the Weyl action over the twisted Chevalley base to describe the cameral
cover and its pullback to a splitting cover. Here `ToralTwist.Weyl.twistedAction`
constructs the action on the ambient twisted toral bundle from the Weyl group
scheme of the outer twist. `twistedAction_invariant` shows that this action
preserves the morphism `E.twistedCover D` to the twisted quotient. These
constructions apply before pulling back along a Hitchin section.

On the split toral space, `ToralDilation.scalar_transport` proves that scalar
dilation commutes with root datum automorphisms. It suffices to test on affine
schemes. There the two operations are scalar multiplication on the linear
generators and precomposition by the inverse transport. Their compatibility
is `dilateToralPoint_transport`.

The outer torsor supplies charts in which this calculation proves commutation
for each constant Weyl element. To include arbitrary group sections,
`ToralTwist.Weyl.commutes` uses the universal element of the constant finite
group times the test scheme, checks the identity on every summand and pulls
back by the graph of the section. Thus the action descends through the changes
of line frame by `Dilation.Commutes.action`. The formula `twistedAction_chart`
recovers the original action in every line frame. The invariance assertion
follows from invariance before twisting and equivariance of the toral cover
under dilation.
