# Translation between Chevalley points of compatible pinnings

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Construction 6.1.17, pp. 205–206, defines the relative Chevalley
valuation. Construction 6.1.21, pp. 207–208, obtains it by descent from
the split Chevalley origin. Proposition 6.1.22, p. 208, places the
Chevalley valuations in one adjoint-torus translation orbit. The
comparison here uses two Galois-compatible pinnings with a common finite
Galois splitting field and the same embedded centralizer torus. The
base valuation is surjective, integer-valued and Henselian.

`GaloisCompatiblePinningData.simpleRoot` transports an indexed simple
root to the torus defined over the splitting field by the centralizer.
`henselianSplitChevalleyOrigin_simpleRoot` evaluates a normalized
simple-root parameter at the split origin using the prolonged field
valuation.

`exists_chevalleyPoint_vadd_and_mem_valueLattice` first identifies the
split apartments and descends the translation between their Galois-fixed
origins to a real cocharacter of the maximal split torus. Restriction
gives the corresponding translation between the relative Chevalley
points. In the direction of a root that is simple in both pinnings, the
proof evaluates the two split origins on the first pinning's unit
parameter point. This point has depth zero at the first origin.
Uniqueness of its parameter in the second chart and compatibility of the
two charts with the root stabilizer put the second parameter in the root
field. Its valuation gives the root component of the translation in that
field's value lattice. Fact 6.5.1, p. 230, uses the positive generator of
this prolonged value group to express the affine jump sets.
