# The spectral comparison for semilinear affinoid probes

## Setting

`X` is an object of `SpaceOverField.{u, v}`: a complete ultrametric
field together with an object of the analytic localization over it.
Morphisms of `SpaceOverField` may change the field. `U` is a
`SemilinearAffinoidProbe X`: an affinoid atlas presentation over the
field of `X` with a chosen chart whose range contains the range of
every chart, and an analytic map `U.inclusion` into `X` that is an
affinoid domain embedding. `U.algebra` is the full affinoid algebra of
the greatest chart, and `U.arrow` is the inclusion as an arrow of
`SpaceOverField` with identity field map. Write `Y` for the source of
`U.arrow`.

For an arrow `a : Y ⟶ Y`, `U.boundedPullback a` of
`SemilinearAffinoidProbeComparison` is the bounded ring map
`U.algebra → U.algebra` obtained from the scalar embedding of the full
algebra and the greatest-chart pullback of the strong representative of
`a`. For `σ : Aut X`, `s : U.algebra` and a real number `ε`,
`U.IsNearIdentity σ s ε` of `SemilinearAnalyticContinuity` asks for an
automorphism `a` of `Y` with `a ≫ U.arrow = U.arrow ≫ σ`, a
quasi-isomorphism `q` onto the presentation of `U` and a strong map `f`
into its scalar extension along the field map of `a` that represent `a`
in the localization, such that on every chart of the common source
every point of the spectrum takes value at most `ε` on the difference
of the pullback of `s` along `f` and its pullback along `q`.

## Declarations

`SpectralNearIdentity σ s ε` is the proposition that there is an
automorphism `a` of `Y` with `a ≫ U.arrow = U.arrow ≫ σ` such that every
point `x` of the Banach spectrum of `U.algebra` satisfies
`x (U.boundedPullback a s - s) ≤ ε`. The square says that `σ` preserves
the probe and restricts to `a`. The bound is the bound `ρ(σ*f − f) ≤ t`
of Berkovich for the maximum `ρ` of the absolute value over the affinoid
domain.

`boundedPullback_chart` holds for every arrow `a : Y ⟶ Y` and every
point `x` of the spectrum of `U.algebra`: the greatest chart sends the
image of `x` under the map of spectra induced by `U.boundedPullback a`
to the image of the chart point of `x` under `underlyingMap a`, the
analytic point map of `a` followed by the projection from the scalar
extension. It is the case of `fieldChangingPullback_chart` of
`FieldChangingTopChartPullbacks` for the probe presentation.

`boundedPullback_of_isNearIdentity` proves that `U.IsNearIdentity σ s ε`
implies `U.SpectralNearIdentity σ s ε`, with the same automorphism `a`.
Greatest-target faithfulness identifies the numerator `f` on the common
representative with the denominator `q` followed by the strong
representative of `a`. The denominator is a quasi-isomorphism, so it
is surjective on points, and every point of the greatest-chart spectrum
of the probe is the image of a point in some chart of the source of
`q`. The formula for composition of bounded pullbacks and evaluation at
this point give the bound on the full probe algebra.

`isNearIdentity_iff_boundedPullback` states, for all `σ`, `s` and `ε`,
that `U.IsNearIdentity σ s ε` is equivalent to
`U.SpectralNearIdentity σ s ε`. The converse direction is
`isNearIdentity_of_boundedPullback` of
`SemilinearAffinoidProbeComparison`. No sign condition on `ε` is
assumed.

`isNearIdentity_of_intertwiningIso` transports the test between probes
of two spaces. Its data are a second object `W` of
`SpaceOverField.{u, v}` and a probe `V` of `W`; an isomorphism
`e : U.topPresentation.overField ≅ V.topPresentation.overField` of the
two probe sources in `SpaceOverField`, which may change the field; an
arrow `j : W ⟶ X`, not assumed invertible, with
`e.hom ≫ V.arrow ≫ j = U.arrow`; automorphisms `σ` of `X` and `τ` of `W`
with `j ≫ σ = τ ≫ j`; and a section `s : U.algebra`. If
`V.IsNearIdentity τ t ε` holds for the pullback `t` of `s` along `e.inv`,
that is `V.topPresentation.fieldChangingPullback U.topPresentation e.inv s`,
then `U.IsNearIdentity σ s ε` holds. The proof takes the restricted
automorphism `b` of the source of `V` from the spectral form of the
hypothesis, conjugates it by `e`, checks the restriction square for `U`
from the two commutation hypotheses, and applies
`spectralBound_of_fieldChangingIso`.

## Scope

The module compares two forms of one function test for one probe and
one automorphism. It does not define a topology on an automorphism
group, and it does not treat compact analytic domains that are not
affinoid probes.

## Source

The function test is that of the subgroups defining the topology of the
automorphism group in V. G. Berkovich, *Vanishing cycles for formal
schemes* (1994), §6, printed pp. 557–558 (PDF pp. 19–20): for an
affinoid domain `U`, a function `f` on it and `t > 0`, the automorphisms
`σ` with `σ(U) = U` and `ρ(σ*f − f) ≤ t`. The morphisms between analytic
spaces over varying fields and the scalar-extension projection are in
Berkovich, *Étale cohomology for non-Archimedean analytic spaces*
(1993), §1.4, printed p. 30 (PDF p. 27). The equivalence with the test
on localization representatives and the transport between probes are
derived from the greatest-chart construction and are not stated by
Berkovich.
