# Geometric cocharacters of a torus quotient

For the torus pair in Kaletha, *Global rigid inner forms*, §3.7,
pp. 44–47, write $q:S\to\bar S$ for the quotient by the finite subgroup.
`torusCoefficients K q` takes the geometric cocharacters of $\bar S$ over
$K$ with their Galois action and the image of `latticeMap q` as the inner
group. The definition works for any homomorphism of commutative group
schemes over a field and any extension $K$. In the torus setting the
intended extension is a separable closure. For a valid `TorusObject`
over a characteristic-zero field the injectivity result in
`TorusObjectMultiple` identifies the source lattice with its image.

`torusAction_latticeMap` gives stability of the inner group. For a
commuting square of homomorphisms, functoriality of `latticeMap` sends
one such image to the other, giving `torusCoefficientMap`. Over a number
field `TorusPlusTor` takes the torsion group of the absolute model using
the algebraic closure, and `torusPlusMap` applies this map of coefficient
pairs. The naturality results in `CocharacterMap` apply to these maps.

`torusCoefficients_full` identifies the full augmentation submodule
with `Rigid.augmentationImage` by writing an inner element as the image
of a source cocharacter. The resulting quotient equivalence restricts to
`torusObstructionEquiv` on torsion. It uses the same lattice convention
as `Rigid.YbarPlusTor` with the full Galois group over the given base field.

When $\bar S$ is a torus over the number field, the finite Galois
splitting result `NormalizerCocycleLift.exists_finiteGalois_torusAction_eq`
provides an open normal subgroup fixing every target cocharacter. For
$\sigma,\tau$ with equal image in the quotient, $\sigma^{-1}\tau$ acts
trivially, so the actions coincide. `exists_splitting_index` takes this
subgroup with exponent one and empty place set. Only splitting is needed
here. One can pass to a tail of an admissible tower by `exists_splitting_tail`.
Finally `torus_localizations_iff` applies **the hypothesis**
`CocharacterExactStatement` to this splitting index, giving the linear
image criterion for torus coefficients under that hypothesis.
