# Bounded pullback between greatest-chart spaces with varying fields

## Setting

The fields `K`, `L`, `M` are objects of `CompleteUltrametricField` in one
universe. A `TopChartPresentation` over a field is an affinoid atlas
presentation with a chosen chart whose range contains the range of every
chart. Here the chart-index and point universes of the presentation agree,
so that `compatibleObject` regards it as an object of the compatible
strong-map category. `overField` is the associated object of
`SpaceOverField`: the field together with the image of the presentation in
the analytic localization. `topAlgebra` is the full affinoid algebra on the
greatest chart. For a field morphism `e : K ⟶ L`, `extendTop P e` is the
scalar extension of the presentation with the same greatest chart. Scalar
extension preserves containment of chart ranges, so the chart remains
greatest.

Take greatest-chart presentations `P` over `M`, `Q` over `L` and `R`
over `K`.

## The pullback

An arrow `f : P.overField ⟶ Q.overField` of `SpaceOverField` gives an
isometric embedding `fieldMap f` of the target field `L` into the source
field `M` and an analytic map from `P` into the scalar extension of `Q`.
Because the extended target has a greatest chart, the published
equivalence `greatestTargetHomEquiv` recovers a unique compatible strong
map with that image in the localization. This is
`fieldChangingRepresentative`, and
`localizationFunctor_map_fieldChangingRepresentative` records its image.
`fieldChangingPullback Q f` is the pullback of this strong map between the
two greatest charts, composed with the scalar embedding of the full
algebra of `Q` into its extension. It is a bounded ring map
`Q.topAlgebra → P.topAlgebra`. It is linear over `L` only through the
field embedding and is not stated as an algebra map.

`fieldChangingPullback_chart` proves that on spectra the pullback is the
underlying point map of `f` in the two greatest charts. The proof uses the
chart equation of the strong representative followed by the scalar
projection of the extended target.

## Functoriality

`fieldChangingPullback_id` proves that the identity arrow has the identity
pullback. The representative of the identity is inverse to the unit
comparison of the identity scalar extension, and the greatest-chart
pullback of that comparison is the scalar embedding.

`fieldChangingPullback_comp` proves, for `f : P.overField ⟶ Q.overField`
and `g : Q.overField ⟶ R.overField`, that the pullback of `f ≫ g` is the
pullback of `g` followed by the pullback of `f`. The representative of the
composite is the composite of the representative of `f`, the scalar
extension of the representative of `g`, and the inverse tower comparison.
At the greatest charts, compatibility gives the composition of the three
algebra pullbacks. The inverse tower comparison carries a directly
extended section to its successive extension, and naturality of the
scalar embedding then gives the composite of the two bounded ring maps.

## Spectral bounds across an isomorphism

`spectralBound_of_fieldChangingIso` takes an isomorphism
`e : P.overField ≅ Q.overField`, endomorphisms `a` of `P.overField` and `b`
of `Q.overField` with `a ≫ e.hom = e.hom ≫ b`, a section `s` of
`P.topAlgebra` and a real number `ε`. Let `t` be the pullback of `s` along
`e.inv`. If every point of the spectrum of `Q.topAlgebra` takes value at
most `ε` on the difference of the pullback of `t` along `b` and `t`, then
every point of the spectrum of `P.topAlgebra` takes value at most `ε` on
the difference of the pullback of `s` along `a` and `s`. By functoriality
the pullback along `e.hom` carries `t` to `s` and intertwines the two
endomorphism pullbacks, and the bound is evaluated at the image of the
given point under the induced map of spectra. The isomorphism may change
the field.

For a semilinear affinoid probe `U`, `topPresentation` is its presentation
with its given greatest chart, and
`fieldChangingPullback_eq_boundedPullback` identifies the pullback of an
endomorphism of the probe with `boundedPullback` of
`SemilinearAffinoidProbeComparison`. The equality holds by definition.

## Source

The construction is derived from the morphisms between analytic spaces
over varying fields in V. G. Berkovich, *Étale cohomology for
non-Archimedean analytic spaces* (1993), §1.4, printed p. 30 (PDF p. 27),
and from the strong morphisms of Definition 1.2.7 and their composition
in §1.2, printed p. 18 (PDF p. 15). Berkovich does not state the
greatest-chart pullback as a separate result.
