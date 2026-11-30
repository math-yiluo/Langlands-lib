# Restriction of semilinear automorphisms to analytic domains

## Setting

The first three declarations concern a single complete ultrametric
field `K` and objects `A`, `B`, `C` of the analytic localization
`LocalizedCategory.{u, v, w}` of saturated atlas presentations over
`K`. For an arrow `j : A ⟶ B`, `IsAnalyticDomainEmbedding j` of
`DomainEtaleFactorizations` says that `j` is an isomorphism of `A` onto
the object of an analytic domain `D` of `B`, followed by the inclusion
of `D`.

The remaining declarations concern objects `K`, `L` of
`CompleteUltrametricField.{u}`, objects `A`, `B` of the compatible
analytic localization `K.CompatibleAnalyticCategory.{u, v}`, and an
arrow `j : A ⟶ B` whose image under `localizedSaturationFunctor` is an
analytic-domain embedding; this is the hypothesis `hj`. The object
`withField K A` of `SpaceOverField` is `A` with its field, and
`i = (fixedFieldAnalyticInclusion K).map j` is `j` as an arrow of
`SpaceOverField` with identity field map. For an arrow `f` of
`SpaceOverField`, `fieldMap f` is its field embedding and
`underlyingMap f` is its map on points, the analytic point map
followed by the projection from the scalar extension.

## Declarations over one field

`IsAnalyticDomainEmbedding.comp_iso` proves that an analytic-domain
embedding `j : A ⟶ B` followed by an isomorphism `e : B ≅ C` is an
analytic-domain embedding. The domain of `C` is the inverse image of
the domain of `B` under `e.inv`.

The proof uses `IsAnalyticDomainEmbedding.mono` from `QuasiEtaleOverMorphismReduction` to cancel an analytic-domain embedding.

`IsAnalyticDomainEmbedding.exists_lift` takes an analytic-domain
embedding `j : A ⟶ B` and an arrow `f : C ⟶ B` such that every point
of `C` is sent by `f` into the range of the point map of `j`. It gives
an arrow `g : C ⟶ A` with `g ≫ j = f`. This is the universal property
of an analytic domain, taken from `exists_localizedDomainLift` of
`InvariantAnalyticDomains`.

## Declarations over varying fields

`mono_fixedField_analyticDomainEmbedding` proves that `i` is a
monomorphism of `SpaceOverField`, so it cancels against arrows that
change the field. Two arrows with equal composites have equal field
maps; their analytic components are then two maps into the scalar
extension of `A` along that field map with equal composites with the
scalar extension of `j`. Scalar extension of `j` is again an
analytic-domain embedding, by
`isAnalyticDomainEmbedding_localizedFunctor_map` of
`GroundFieldExtensionAnalyticDomains` and the comparison of scalar
extension with saturation, so it is monic.

`exists_semilinearDomainLift` takes an object `Z` of the compatible
analytic localization over `L` and an arrow
`f : withField L Z ⟶ withField K B` whose field map is an isomorphism
of fields, such that `underlyingMap f` sends every point into the range
of `underlyingMap i`. It gives an arrow `g : withField L Z ⟶ withField K A`
with `fieldMap g = fieldMap f` and `g ≫ i = f`. Since the field map is
an isomorphism, the scalar projections are bijective on points, so the
range of the scalar extension of `j` is the inverse image of the range
of `j`; the lift is then `exists_lift` for the scalar extension of `j`.
The statement is not proved for a field map that is only an isometric
embedding.

`exists_analyticDomainRestriction` takes `σ : Aut (withField K B)` with
`underlyingMap σ '' range (underlyingMap i) = range (underlyingMap i)`.
It gives `a : Aut (withField K A)` with `a ≫ i = i ≫ σ`. The lifts of
`i ≫ σ` and `i ≫ σ⁻¹` are mutually inverse by cancellation of `i`. The
hypothesis is equality of the image with the domain, not inclusion.

`analyticDomainRestriction` is an automorphism chosen by
`exists_analyticDomainRestriction`, and
`analyticDomainRestriction_comm` is its square `a ≫ i = i ≫ σ`. Since
`i` is monic, the square determines `a`; the module has no separate
declaration for this uniqueness.

`fieldMap_analyticDomainRestriction` proves that the restriction has
the same field map as `σ`.

`invariantAnalyticDomainAction` takes a group `G` in any universe and
a homomorphism `ρ : G →* Aut (withField K B)` such that every `ρ g`
satisfies the image equality above. It is the homomorphism
`G →* Aut (withField K A)` sending `g` to the restriction of `ρ g`. The
identity and multiplication laws follow by cancelling `i`.
`invariantAnalyticDomainAction_comm` is the square
`(invariantAnalyticDomainAction g) ≫ i = i ≫ ρ g`.

## Scope

No topology on `G` appears, and the module does not prove that the
restricted action is continuous when `ρ` is. The domain inclusion has
identity field map. The module does not treat automorphisms that move
the domain to another domain.

## Source

The universal property of an analytic domain is V. G. Berkovich,
*Étale cohomology for non-Archimedean analytic spaces* (1993), §1.3,
after Definition 1.3.1, printed p. 23 (PDF p. 20): for a morphism
`φ : Z → X` with `φ(Z) ⊂ Y` there is a unique `ψ : Z → Y` with
`φ = νψ`. The ground field extension functor and the morphisms between
analytic spaces over varying fields are in §1.4, printed p. 30 (PDF
p. 27). The condition `σ(U) = U` on an automorphism and a compact
analytic domain is part of the definition of the subgroups `G_ε(X)` in
Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
(unfinished manuscript, 1995–1996), §1.1, pp. 1–2. Berkovich states
the universal property for morphisms over one field; the factorization
of an arrow over a field isomorphism and the restricted action are
derived from it here and are not stated in these sources.
