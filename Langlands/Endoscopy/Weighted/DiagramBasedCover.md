# Pinned equivariance of the derived covering map

The cocharacter comparison in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.3, pp. 150–151, uses the derived
covers with their Galois actions. `DiagramDerivedCover.ofTorus`
provides the equivariance needed in `DiagramDerivedCover` for a
covering morphism with a torus map defined over the ground field.
It requires the factorization through the simply connected cover
of the derived group, commutativity of the torus square after
extension of scalars and an index bijection carrying simple roots
to simple roots in both directions. Roots must pull back and
coroots push forward according to this bijection.

`star_of_corrected` is the lattice argument. Suppose two based
automorphisms intertwine after a Weyl correction on each side.
Lift the inverse target correction through the cover by
`DiagramLieCoverLattice.weyl_to_A`. Only a source correction
remains. The coroot identity and injectivity of the target coroot
indexing show that the corrected source action on indices agrees
with the based target action under the bijection. Thus the corrected
source action preserves the base. Its Weyl correction also preserves
the base and is therefore trivial.

`ofTorus` uses postcomposition on cocharacters. Associativity gives
the torus square on individual cocharacters and identifies the root
evaluations by the pinned lattice pairings. `DiagramPinned.actualAction`
expresses the ordinary Galois actions as Weyl corrections of the star
actions. Naturality of the ordinary actions under the rational torus
map supplies the corrected identity, so `star_of_corrected` gives
the required star identity.
