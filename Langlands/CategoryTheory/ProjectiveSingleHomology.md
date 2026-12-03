# Morphisms out of a shifted projective object

For an abelian category with a derived category and a projective object `P`,
`homologyFunctor_zero_map_bijective_of_projective` proves that `H⁰` is bijective
on the morphisms from `P[0]` to any object `E`. The shifted version applies in
degree `n` when the source is isomorphic to `P[0][-n]`.

`singleFunctor_zero_hom_eq_zero_of_projective` first treats an object with
cohomology in degrees at most `-1`. The derived category supplies a representative
complex concentrated in those degrees. The projective-source vanishing theorem
`DerivedCategory.from_singleFunctor_obj_eq_zero_of_projective` kills the morphism
to the representative, hence the original morphism.

Use the truncation triangle at degree zero. The vanishing result applies to
the first vertex and to its shift by one. The exact sequences of morphisms
from `P[0]` therefore give a bijection on passage to the third vertex.
On that vertex the source is in degrees at most zero and the target in degrees
at least zero, so `DerivedCategory.homologyFunctor_map_bijective_of_isLE_of_isGE`
applies. The truncation map is an isomorphism on `H⁰`, which transports the
bijection to `E`. The shifted result uses the fully faithful shift functor,
the identification of the shifted source with `P[0]`, and the shift comparison
for cohomology. Bijections transport along an isomorphism of sources by
precomposition, as in `map_bijective_of_source_iso`.
