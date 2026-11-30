# Scalar extensions as spaces with a continuous semilinear coefficient action

This module packages the scalar extension of Hausdorff analytic spaces, with
the action of a topological group through isometric coefficient
automorphisms, as a functor to `SemilinearGSpace G` (module
`SemilinearEquivariantEtaleSite`). The continuity tests are taken from the
proposition `CoefficientActionContinuityStatement` (module
`CoefficientActionContinuityStatement`), which enters as an explicit
hypothesis `hc`; this module does not prove that proposition.

## Hausdorff spaces and their scalar extensions

`hausdorffCompatibleProperty K` is the property of an object `X` of
`K.CompatibleAnalyticCategory` that its underlying space
`K.underlyingSpace.obj X` is Hausdorff.

`t2Space_scalarExtendedSpace e X hX` proves that for an isometric embedding
`e : K ⟶ L` and such an `X` the scalar extension `scalarExtendedSpace e X`
has Hausdorff underlying space. The proof writes `X` as the localization of
a compatible presentation (`localizedObjectEquiv`) and applies
`t2Space_chartSystem` (module `GroundFieldExtensionHausdorff`) to the atlas of
that presentation: the extended chart ranges are inverse images of the
original compact chart ranges, and the compact-intersection criterion applies.

`hausdorffCompatibleProperty_saturationInverse K Y hY` proves that an object
`Y` of the localization of saturated atlases
(`SaturatedAtlasPresentation.LocalizedCategory`) whose underlying space
`SaturatedAtlasPresentation.localizedSpaceFunctor.obj Y` is Hausdorff goes,
under the inverse of `localizedSaturationEquivalence` (module
`LocalizedSaturationEquivalence`), to an object with
`hausdorffCompatibleProperty K`. The proof uses that the equivalence preserves
the underlying-space functors (`localizedSaturationEquivalence_spaceFunctor`),
so the space of the inverse image is the space of its saturation, and the
counit of the equivalence at `Y` gives a homeomorphism of that space with the
space of `Y`.

## The functor

Fix a topological group `G`, a homomorphism
`φ : G →* CoefficientAutomorphisms e` and the hypothesis `hφ` that every orbit
map `g ↦ coefficientFieldMap (φ g) a`, `a : L`, is continuous.
`coefficientSemilinearGSpaceFunctor e hc G φ hφ` is the functor

`(hausdorffCompatibleProperty K).FullSubcategory ⥤ SemilinearGSpace G`

obtained by lifting the composite of

1. the inclusion of the Hausdorff full subcategory,
2. `coefficientEquivariantScalarExtension e` (module
   `GroundFieldExtensionEquivariantFunctor`), which sends `X` to its scalar
   extension with the action of `CoefficientAutomorphisms e` by coefficient
   lifts, and maps over `K` to their equivariant extensions, and
3. restriction of the acting group along `φ` (`Action.res`)

through the full subcategory `SemilinearGSpace G`. The lift needs the two
conditions of `semilinearGSpaceProperty`: Hausdorffness, from
`t2Space_scalarExtendedSpace`, and `IsContinuousSemilinearAction` for the
restricted action, from `hc` applied to `e`, `X`, `G`, `φ`, the Hausdorffness
of `X` and `hφ`.

Three laws hold by definition (`rfl`):

- `coefficientSemilinearGSpaceFunctor_ι`: composing with the inclusion of
  `SemilinearGSpace G` gives the composite of 1–3 above;
- `coefficientSemilinearGSpaceFunctor_obj_V`: the underlying space of the
  image of `X` is `scalarExtendedSpace e X`;
- `coefficientSemilinearGSpaceFunctor_obj_ρ`: the group element `g` acts by
  the coefficient lift `coefficientLift e X (φ g)`.

## Sources

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
(unfinished manuscript, 1995–1996), registered as
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`
(folder SHA-256
`e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`, PDF
member SHA-256
`91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`), §1.1,
printed p. 2: "An analytic space X endowed with a continuous action of a
topological group G will be called a G-space", and Example 1.1.1(i), the
continuous action of `Gal(k^s/k)` on the scalar extension of a `k`-analytic
space to the completion of an algebraic closure.

V. G. Berkovich, *Vanishing cycles for formal schemes* (1994), registered as
`berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`, §6,
printed p. 557 (PDF p. 19), where all analytic spaces are Hausdorff, and
Proposition 6.4, printed p. 559 (PDF p. 21), the source of Example 1.1.1(i).

The functor is derived from these sources. They treat the completion of an
algebraic closure with its Galois group; the functor allows any extension `L`
and any topological group acting through isometric automorphisms over `K`
with continuous orbits, under the hypothesis `hc`. The page of
`CoefficientActionContinuityStatement` explains why the source argument
covers this case.
