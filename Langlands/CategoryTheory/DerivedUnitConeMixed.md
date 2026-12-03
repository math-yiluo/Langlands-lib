# Mixed pasting for derived exchanges of unit cones

`derivedUnitCone_mixed_hom₃` compares two orders of exchanges between derived unit cones.
One square relates two different units. Each of the other squares exchanges one unit with itself.
The ordinary comparisons on the special pullbacks and on the generic pullbacks must agree
on the composite, through the specified isomorphisms of the composite functors. These
isomorphisms must lift to the corresponding comparisons on localized cochain complexes.

The proof uses the composite in the first order as a common exchange. The comparison of
its first vertex is the pasted square of special pullbacks. The comparison for the generic
pullbacks is the pasted square in the orientation for taking mates. `unitExchangeSnd_paste_along`
then proves compatibility of both pastings on the second vertex. For either order,
`derivedConeTriangleExchangeWithUnit_comp_hom₃` computes the derived exchange on the third
vertex. The two computations use the same common exchange.

`compositeCochainFactors` forms the comparison on localized complexes for a composite
functor. It uses the composition comparison for mapping homological complexes, which
commutes with the cochain shifts and has identity components on complexes.
