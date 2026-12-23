# Diagonal arrow groupoid on the pinned geometric fibre

This is the geometric application of `DiscQuotient` and `DiscOrbits` to the
pinned data of `KostantGeometricProduct`. The gluing and twisting morphism
and the diagonal relation are motivated by Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §4.15, pp. 84–85.

`ProductPresentation` combines an arrow presentation of a functor with the
groupoid property of the target and essential surjectivity. Its `equivalence`
compares the category of presented arrows with the target. Its `classes`
is the bijection from the quotient of the source objects by existence of a
presented arrow to isomorphism classes of target objects. Both use the given
functor on objects. `productPresentation` uses `gerbeFrames` to construct
the arrows of `diagonal` and `productMap_essSurj_of_punctures` for coverage.

Take the pinned Kostant and centralizer data, a reduced root datum with
finite free lattices, good characteristic, compatible actions of a finite
outer group, a line bundle and a smooth separated curve of relative
dimension one over an algebraically closed field. Work over an algebraically
closed extension. Choose a finite set of closed marks with coordinates, a
parameter regular semisimple off the marks, and a reference pair in the
line-twisted Hitchin fibre.

`ToralTwist.KostantPair.Centralizer.geometricProduct` applies the construction
to the twisted characteristic map and full twisted centralizer. The gerbe
is `lineGerbe`, the inclusion of opens is `lineRegular_preimage`, and
`linePunctureSections` gives the section hypothesis. Thus one can apply
`equivalence` and `classes` to this presentation. By `diagonal_orbits_iff`,
one local Picard tuple must translate the source pair modifications to the
target and tensor with the target global torsor after gluing to recover the
source global torsor.

Translation is induced by framed gluing and composition is transported by
the arrow bijections. This result does not identify a quotient of reduced
local spaces, establish properness or the Deligne–Mumford property, or
prove a homeomorphism of stacks.
