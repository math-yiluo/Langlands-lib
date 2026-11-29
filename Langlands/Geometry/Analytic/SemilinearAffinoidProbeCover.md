# Locality of the full semilinear affinoid function test

## Setting

`X` is an object of `SpaceOverField.{u, v}`: a complete ultrametric
field together with an object of the analytic localization over it.
Morphisms of `SpaceOverField` may change the field. A
`SemilinearAffinoidProbe X` is an affinoid atlas presentation over the
field of `X` with a chosen chart whose range contains the range of
every chart, and an analytic map into `X` that is an affinoid domain
embedding. For a probe `U`, `U.algebra` is the full affinoid algebra of
the greatest chart, `U.topPresentation.overField` is the source of the
probe as an object of `SpaceOverField`, and `U.arrow` is the inclusion
as an arrow of `SpaceOverField` into `X` with identity field map.

For `σ : Aut X`, `s : U.algebra` and a real number `ε`,
`U.IsNearIdentity σ s ε` is the function test of
`SemilinearAnalyticContinuity`. By `isNearIdentity_iff_boundedPullback`
of `SemilinearAffinoidProbeTest` it is equivalent to the existence of
an automorphism `a` of the source of `U` with
`a ≫ U.arrow = U.arrow ≫ σ` such that every point `x` of the Banach
spectrum of `U.algebra` satisfies `x (U.boundedPullback a s - s) ≤ ε`.

The index type `I` of a cover lies in an arbitrary universe `z`.

## Declarations

`Cover U I` is a structure with four fields: a family `obj` of probes
of `X` indexed by `I`; for each `i` an arrow `inclusion i` of
`SpaceOverField` from the source of `obj i` to the source of `U`; the
equations `inclusion i ≫ U.arrow = (obj i).arrow`; and joint
surjectivity, namely that every point of the underlying space of the
source of `U` is the image under `underlyingMap (inclusion i)` of a
point of the source of `obj i` for some `i`. The structure does not
ask the inclusions to be affinoid domain embeddings, and it does not
ask `I` to be finite.

`Cover.transport` takes a second probe `V` of `X`, an isomorphism `e`
in `SpaceOverField` from the source of `U` to the source of `V` and the
equation `e.hom ≫ V.arrow = U.arrow`. It gives the cover of `V` with the
same members and the inclusions `inclusion i ≫ e.hom`.

`Cover.sectionRestriction i` is the bounded ring map from `U.algebra`
to `(obj i).algebra` given by `fieldChangingPullback` of
`FieldChangingTopChartPullbacks` for the arrow `inclusion i`.

`Cover.range_arrow_eq_iUnion` proves that the range of
`underlyingMap U.arrow` in the underlying space of `X` is the union
over `i` of the ranges of `underlyingMap (obj i).arrow`.

`Cover.spectrum_jointly_surjective` proves that every point of the
Banach spectrum of `U.algebra` is the image of a point of the spectrum
of some `(obj i).algebra` under the map of spectra induced by
`sectionRestriction i`. The proof lifts the chart point through the
joint surjectivity of the cover and the surjectivity of the greatest
chart of the member, and compares the two points with
`fieldChangingPullback_chart` and injectivity of the greatest chart of
`U`.

`Cover.isNearIdentity` takes `σ : Aut X`, `s : U.algebra` and a real
number `ε`. If `(obj i).IsNearIdentity σ (sectionRestriction i s) ε`
holds for every `i`, then `U.IsNearIdentity σ s ε` holds. The bound
`ε` is the same for all members and for `U`, and no sign condition on
`ε` is assumed. The proof has four steps. Each member's test gives
that `σ` preserves the image of that member, so by
`range_arrow_eq_iUnion` it preserves the image of `U`, and
`restriction` of `SemilinearAffinoidProbeRestriction` gives an
automorphism `a` of the source of `U` with
`a ≫ U.arrow = U.arrow ≫ σ`. The spectral form of the member's test
gives an automorphism `b` of the source of the member with its own
restriction square, and since `U.arrow` is a monomorphism,
`inclusion i ≫ a = b ≫ inclusion i`. By `fieldChangingPullback_comp`
the restriction of `U.boundedPullback a s` to the member is the bounded
pullback along `b` of the restricted section. Every point of the
spectrum of `U.algebra` comes from a member by
`spectrum_jointly_surjective`, and the member's bound gives the bound
at that point.

`Cover.eventually_isNearIdentity` assumes that `I` is finite. Its data
are a group `G` with a topology, a group homomorphism `ρ : G →* Aut X`,
a section `s : U.algebra` and a real number `ε`. No compatibility of
the topology with the group structure and no continuity of `ρ` are
assumed. If for every `i` the test
`(obj i).IsNearIdentity (ρ g) (sectionRestriction i s) ε` holds for all
`g` in a neighbourhood of the identity of `G`, then
`U.IsNearIdentity (ρ g) s ε` holds for all `g` in a neighbourhood of the
identity. The finite intersection of the neighbourhoods is a
neighbourhood on which `Cover.isNearIdentity` applies.

## Scope

The module does not construct covers: it does not prove that a compact
analytic domain or a probe has a finite cover by probes of a
prescribed kind. It treats one section of the covered probe and its
restrictions; it does not derive the test for a section of a member
that is not a restriction. It does not define a topology on an
automorphism group.

## Source

The function test is that of the subgroups defining the topology of
the automorphism group in V. G. Berkovich, *Vanishing cycles for
formal schemes* (1994), §6, printed p. 557 (PDF p. 19): for a compact
analytic domain `U`, a function `f` on it and `t > 0`, the
automorphisms `σ` with `σ(U) = U` and `ρ(σ*f − f) ≤ t`, where `ρ` is
the maximum of the absolute value. On printed p. 558 (PDF p. 20),
before Proposition 6.1, Berkovich remarks that every element of `E(X)`
is bounded below by an infimum of elements given by triples
`(U, f, t)` with `U` an affinoid domain. Berkovich gives no proof of
that remark and does not state the recombination along a cover proved
here; the statements of this module are derived from the
greatest-chart pullbacks of the given inclusions.
