# The specified generic fibre of a resolution of a curve model

`isIntegral_of_smoothProperCurve_genericFibre` proves that a flat model over a
discrete valuation ring is integral when its generic fibre is a smooth proper
geometrically connected curve. The curve is locally Noetherian, connected, and
regular, hence integral. Its dimension is at most one by the dimension bound
for smooth schemes over a field. The local ring at a closed point of the
proper curve has dimension one, which gives the reverse inequality.
The generic-point inclusion of the base is
scheme-theoretically dominant, and flat base change gives the same property for
the inclusion of the generic fibre. Consequently the model is reduced and the
closure of the image of the irreducible generic fibre is the whole model.

`properBirationalGenericFibreLift` constructs the lift of the given generic-fibre
inclusion `i : C ⟶ X` through any proper birational morphism `r : Y ⟶ X` of
integral schemes. The pullback of `r` along `i` is an open subscheme of `Y`
containing the generic point, and its map to `C` is proper and birational.

The target `C` is normal, locally Noetherian, and has dimension at most one.
Each of its stalks is therefore a valuation ring. The stalk of the pullback at
a point above it is a local subring of the same function field and dominates
the target stalk. Maximality of a valuation ring among local subrings ordered
by domination makes the stalk map an isomorphism. The stalk criterion gives
quasi-finiteness, and Zariski's Main Theorem gives an open immersion. Properness
and dominance make this open immersion surjective.

The inverse of this isomorphism followed by the inclusion into `Y` gives
`j : C ⟶ Y`. Pasting pullbacks proves that `j` exhibits the specified generic
fibre for `r ≫ x`, and commutativity gives `j ≫ r = i`. Any second lift defines
a section of the same isomorphism by the pullback universal property, so it
agrees with `j`. If `Y` is regular and `X` is proper over the DVR,
`exists_regularProperModel_of_properBirational` gives the regular proper model
with this inclusion. The composite sends the generic point of its integral
source to the generic point of the DVR, which proves flatness.

This implements the generic-fibre step of the Stacks Project, version
`ed88ff78`, *Semistable Reduction*, Lemma 8.3 (0C2U), pp. 33–34. The valuation
stalk argument and its consequence on normal curves are the cases used there
from *Varieties*, Lemma 17.3 (0BFP). [Stacks 0C2U](https://stacks.math.columbia.edu/tag/0C2U), [Stacks 0BFP](https://stacks.math.columbia.edu/tag/0BFP).
