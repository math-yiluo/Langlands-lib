# A rational direction in the integral diagram

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
pp. 147–148, the original parabolic determines a Levi in the barred
group. `DiagramRationalDirection` describes a cocharacter on the fixed
torus of the unramified diagram that can be used for this construction.
It takes a cocharacter $x$ defined over the base field, its barred
coordinate $y$, dominance in the original torus, centrality of the
quotient cocharacter in the original endoscopic Levi and the geometric
comparison at $y$.

## Passing through a geometric comparison

`of_inner` applies to a cocharacter of a pinned torus whose image under
an inner comparison agrees with the base change of a rational central
cocharacter. Centrality passes through base change and back through
the inverse isomorphism. Every root restricts trivially to this central
cocharacter, giving membership in the central lattice.

The lemma `transport` expresses Galois transport of a composite using
the pullback of the geometric morphism. Applied to the comparison, the
composite is fixed because it comes from the ground field. The pullback
of the comparison differs by an inner automorphism, which fixes the
central cocharacter. Cancelling the comparison and the automorphism and
using injectivity of the torus inclusion proves ordinary Galois
fixedness. The Weyl correction to the pinned action fixes the central
lattice, so pinned fixedness follows too.

## The quotient torus

The quotient cocharacter is the composite of $x$ with the inclusion
of the fixed torus and the quotient map. Its image in the connected
centralizer of $\epsilon$ is central by injectivity of the centralizer
inclusion. Given the comparison of the unramified coordinates and
agreement of the two projections, `chart` identifies the geometric
image of this rational quotient cocharacter with the image of $y$
in the lattice diagram. This uses the commutative square of torus
maps and injectivity of the endoscopic coordinate map.

`projected` now obtains centrality and pinned fixedness from `of_inner`
on the source side of `DiagramAmbientComparisons`. With the pinned
cover and folding data of `DiagramParabolicLift`, `parabolic` supplies
the input to `DiagramParabolicMatching`. The rational cocharacter and
geometric comparison are given data throughout.
