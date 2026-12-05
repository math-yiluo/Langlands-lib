# A torus neighbourhood meeting each regular conjugacy class at most once

For regular elements of a rational maximal torus, an ambient conjugator
normalizes the torus because the torus is the full centralizer of either
element. The normalizer modulo the torus is finite. Its nonidentity elements
move a given regular point, again because its full centralizer is the torus.

Choose disjoint neighbourhoods of the point and of its image under each
nonidentity normalizer class. Intersect the neighbourhoods of the point
with the inverse images of those of the images. On this open intersection,
two conjugate points are equal (`exists_isOpen_regularPoint_conjugacy_injective`).

The ordinary conjugation map is injective on the product of the full
centralizer quotient with such a torus neighbourhood
(`injOn_ordinaryOrbitMap_of_conjugacy_injective`). Equal images first
identify the two torus parameters by conjugacy. With the parameter fixed,
the ratio of the two conjugators centralizes it and hence belongs to the
torus, so their cosets agree.

## Use in the localized construction

This slice is the torus factor of the conjugation boxes.
`exists_conjugationBox_neighbourhood` in `OrdinaryConjugationBoxChoice`
intersects it with further neighbourhoods of the point, and
`CyclicInductionLocalizedTests` builds its matching tests from the resulting
boxes. Since such a box meets each regular conjugacy class in at most one
torus point, its orbital integrals and its measure are given by the box
formulas of `ConjugationBoxOrbitalIntegral` and `OrdinaryWeylOrbitBox`. This
is a localized form of the Weyl-integration argument of Henniart–Herb,
*Automorphic induction for GL(n) (over local non-archimedean fields)*, §3.11,
printed pp. 144–146.
