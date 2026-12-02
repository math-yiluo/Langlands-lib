# Strict localization along a universal homeomorphism

For a universal homeomorphism `ρ : Z ⟶ W` and a point `z : Spec Ω ⟶ Z` with `Ω`
separably closed, `AlgebraicGeometry.Scheme.isPullback_strictLocalization_of_isUniversalHomeomorphism`
shows that the strict localization of `Z` at `z` is the pullback of the strict
localization of `W` at `z ≫ ρ` along `ρ`. The horizontal map in this square is
the canonical `strictLocalizationMap ρ z`. The strict localization is the
spectrum of the strict henselization of the local ring at the image of the
point, with the separable closure specified by the point.
[Stacks Project, Lemma 59.33.1 (04HX)](https://stacks.math.columbia.edu/tag/04HX),
[Definition 59.33.2 (03PS)](https://stacks.math.columbia.edu/tag/03PS).

The projection from the pullback to the strict localization of `W` is a
universal homeomorphism, so it is affine and integral. The pullback is
therefore affine. In its coordinate ring, integrality and bijectivity on prime
spectra give a unique maximal ideal over the maximal ideal of the base. The
coordinate ring is henselian by `HenselianLocalRing.of_isIntegral`. Its residue
field is algebraic over the separably closed residue field of the base, so it
is separably closed as well.

The geometric point induced by `z` on the pullback lies over its closed point.
Both its image and the image of the closed point under the projection are the
closed point of the strict localization of `W`. With the affine chart
`P.isoSpec.inv` of the pullback `P`, the pointed universal property in
`exists_isIso_comp_eq_strictLocalizationToPullback` identifies the canonical
comparison map `strictLocalizationToPullback ρ z` as an isomorphism. The
pointed map and its compatibility with the structural maps use functoriality
of strict henselization.
[Stacks Project, Lemma 10.155.10 (04GU)](https://stacks.math.columbia.edu/tag/04GU).

For algebraically closed `Ω`, the theorem
`AlgebraicGeometry.Scheme.isPullback_strictHenselization_of_isUniversalHomeomorphism`
transports the square to the `strictHenselizationScheme` model. The isomorphism
from `smallStrictHenselizationColimitIso` respects structural maps and point
evaluations. The latter compatibility follows by comparing the evaluating maps
on each pointed affine étale neighbourhood of the colimit.
`strictHenselizationMap_existsUnique` then identifies the transported
horizontal map with any `r` satisfying the structural and point equations in
the theorem.
