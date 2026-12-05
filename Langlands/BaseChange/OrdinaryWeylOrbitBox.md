# The Haar measure of a product box in an ordinary Weyl chart

Restrict an ordinary Weyl chart to a product of an open quotient set and an
open torus set on which the discriminant density is constant. The orbit map
embeds the chart as an open set. Within the chart, the inverse image of the
image of the product is that product itself. Evaluating the chart's
pushforward equality on this image gives the weighted product measure of
the box. Since its density is constant, this measure is the product of the
two coordinate volumes and the density (`measure_ordinaryOrbitMap_prod`).

For compact open coordinate sets the box indicator is a Schwartz–Bruhat
function (`ordinaryOrbitBoxTest`). On a torus slice where the full orbit map
is injective, the indicator restricted to one orbit is the indicator of the
quotient coordinate if the torus coordinate belongs to the box, and zero
otherwise. Integration gives the quotient volume times this torus indicator
(`integral_indicator_ordinaryOrbitMap_prod`). The same evaluation holds with an
orbital weight that is one on the quotient coordinate of the box.

## Conjugation boxes

For a subgroup `K` of `GL_n(F)` and a set `B` of regular points of a rational
maximal torus `T`, the conjugation box `conjugationBox K B` of
`ConjugationBoxOrbitalIntegral` is the Weyl image of the product of the image of
`K` in `T \ GL_n(F)` with `B` (`conjugationBox_eq_image`).

Let `K` be a compact open subgroup, and let the product of its image with an
open `B` lie in a Weyl chart on which the discriminant weight is a constant `w`.
Take the chart for Haar measures `μ` on `GL_n(F)` and `μ_T` on `T` and a
compatible quotient measure `ν`. `measure_conjugationBox` shows that the box is
open and

`μ(box) = w · (μ(K) / μ_T(T ∩ K)) · μ_T(B)`.

The quotient factor is the mass of the image of `K`, computed by the Library's
`IsCompatible.measure_compactOpenDoubleCoset` at the representative `1`.
`integral_conjugationBox` integrates a constant over the box.

This local form of Weyl integration supplies the volumes in the character
calculation of Henniart–Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, §3.11, printed pp. 144–146.
