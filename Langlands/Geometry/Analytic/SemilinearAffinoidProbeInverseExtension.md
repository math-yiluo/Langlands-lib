# Inverse scalar extension of affinoid probes

## Setting

`K` and `L` are complete ultrametric fields in universe `u`, and
`e : K ⟶ L` is a morphism of `CompleteUltrametricField.{u}`, that is, a
norm-preserving ring homomorphism, which is assumed to be an
isomorphism of that category (`[IsIso e]`). Write `d` for its inverse
`inv e : L ⟶ K`. `X` is an object of
`K.CompatibleAnalyticCategory.{u, v}`, the localized category of
compatible affinoid atlas presentations over `K`. No Hausdorff or
compactness assumption is made on `X`.

Write `Q` for the localization functor on compatible presentations,
`R` for the localized saturation functor, `compatibleExtend f` for
scalar extension of compatible presentations along a field morphism `f`
and `localizedExtend f` for the functor it induces on localized
categories. `withField K X` is `X` regarded as an object of
`SpaceOverField`, the category of analytic spaces over varying fields;
an arrow `Y ⟶ Z` of `SpaceOverField` has a field map from the field of
`Z` to the field of `Y`. For an isomorphism `f` of fields starting at
the field of `Z`, `scalarExtensionIso Z f`, defined in
`FixedFieldNormalization`, is the isomorphism from the scalar extension
of `Z` along `f` to `Z` whose underlying arrow is the Cartesian
projection `scalarExtensionArrow Z f`.

The ambient object of the given probe is the scalar extension
`withField L ((localizedExtend e).obj X)`. A `SemilinearAffinoidProbe`
of an object of `SpaceOverField`, defined in
`SemilinearAnalyticContinuity`, consists of a compatible presentation
`atlas` over the field of the object, an index `chart` of its atlas
whose chart range contains the range of every chart, and a map
`inclusion` from `Q.obj atlas` to the space of the object whose image
under `R` is an affinoid domain embedding; `arrow` is the inclusion as
an arrow of `SpaceOverField` with identity field map. Throughout, `U`
is a probe of `withField L ((localizedExtend e).obj X)`.

## Declarations

`inverseScalarExtensionProbe e U` is a probe of `withField K X`. Its
presentation is `(compatibleExtend d).obj U.atlas`, the scalar
extension of the presentation of `U` along the inverse isomorphism. Its
greatest chart is the index `U.chart`: scalar extension keeps the index
type of the atlas, and `range_chart_subset_iff` shows that containment
of chart ranges is the same before and after extension. Its inclusion
is `(localizedExtend d).map U.inclusion` followed by the map
`(localizedExtend d).obj ((localizedExtend e).obj X) ⟶ X` obtained by
composing three isomorphisms: the inverse of the tower comparison
`localizedExtendComp e d`, which identifies the twice extended object
with the extension of `X` along `e ≫ d`; the transport along the
equality `e ≫ d = 𝟙 K`; and the unit comparison `localizedExtendId K`,
which identifies the extension along the identity with `X`.

The affinoid domain condition of this probe is proved as follows. The
object `X` is `Q.obj A` for a compatible presentation `A` over `K`, so
`U` is a probe of `withField L (Q.obj B)` with `B` the extension of `A`
along `e`. By `exists_iso_saturatedChartProbe` of
`SemilinearAffinoidProbeNormalization`, the inclusion of `U` is an
isomorphism of localized presentations followed by `Q.map` of the
strong inclusion `saturatedChartStrongInclusion B i` of a chart `i` of
the saturation of `B`. That strong inclusion is a domain embedding of
compatible presentations: it is the restriction to the original atlases
of the composite of a saturation comparison isomorphism with the
inclusion of a chart domain. Scalar extension along `d` preserves
domain embeddings (`compatibleMap_isDomainEmbedding`). The composite of
the three comparison maps above is `Q.map` of a morphism of compatible
presentations from the twice extended presentation of `A` to `A` which
is a quasi-isomorphism, because the tower comparison and the transport
are isomorphisms and the unit comparison is a quasi-isomorphism
(`unitCompatibleMap_isQuasiIso`). The composite of the extended strong
inclusion with it is therefore a domain embedding, and its source has a
chart containing all others, so `R` sends its localization to an
affinoid domain embedding
(`isAffinoidDomainEmbedding_map_of_greatestChart`). Precomposing with
the image under `R` of the extended isomorphism gives the condition for
the inclusion of `inverseScalarExtensionProbe e U`.

`inverseScalarExtensionProbeIso e U` is an isomorphism of
`SpaceOverField` from
`withField K (Q.obj (inverseScalarExtensionProbe e U).atlas)`, the
source of the arrow of the new probe, to `withField L (Q.obj U.atlas)`,
the source of the arrow of `U`. It is
`scalarExtensionIso (withField L (Q.obj U.atlas)) d`; its field map is
`d` by `fieldMap_scalarExtensionIso_hom`.

`inverseScalarExtensionProbe_comm` proves that the composite of
`(inverseScalarExtensionProbeIso e U).hom`, the arrow `U.arrow` and
`(scalarExtensionIso (withField K X) e).hom`, the projection from the
scalar extension of `X` to `X`, equals the arrow of
`inverseScalarExtensionProbe e U`. The proof uses the naturality of the
Cartesian projections for maps over a fixed field
(`scalarExtendedFunctor_projection`), applied to `d` and `U.inclusion`,
and the identification of the composite of the two Cartesian
projections along `d` and along `e` with the image in `SpaceOverField`
of the composite of the three comparison maps.

## Scope

The embedding `e` must be an isomorphism of fields; the module does not
descend probes along a proper field extension. The ambient object must
have the form `withField L ((localizedExtend e).obj X)`. The module
does not prove that `inverseScalarExtensionProbe` is inverse to scalar
extension of probes along `e`, in either order, and it does not state
that the construction is functorial in `U` or compatible with
composition of field isomorphisms. It states no function test on either
probe and does not compare the algebras of the two greatest charts
beyond the isomorphism of the probe sources in `SpaceOverField`.

## Source

Ground field extension and its projection are those of V. G.
Berkovich, *Étale cohomology for non-Archimedean analytic spaces*,
Publ. Math. IHÉS 78 (1993), §1.4, printed p. 30 (PDF p. 27): for a
non-Archimedean field `K` over a fixed non-Archimedean field `k` there
is a ground field extension functor with a map from the extension to
the original space. That passage works over the fixed field `k`: its
objects are pairs `(K, X)` with `K` a non-Archimedean field over `k`,
and a morphism `(L, Y) → (K, X)` is an isometric embedding `K ↪ L`
over `k`, that is, one commuting with the structural embeddings of
`k`, together with a morphism from `Y` to the extension of `X` to `L`.
`SpaceOverField` imposes no base field: its field maps are arbitrary
norm-preserving ring homomorphisms between complete ultrametric
fields, and the field isomorphism `e` is not required to commute with
structural embeddings of any base field. This absolute convention is the one of V. G.
Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
(unfinished manuscript, 1996), §1.1, p. 1, first two paragraphs: an
analytic space is a pair `(k, X)` with `k` any non-Archimedean field,
a morphism `(K, Y) → (k, X)` is an isometric embedding `k ↪ K` with a
morphism of `K`-analytic spaces from `Y` to the extension of `X` to
`K`, and an automorphism of a `k`-analytic space induces an isometric
automorphism of `k`. The manuscript's later convention that all
analytic spaces are Hausdorff is not used here. Neither
of the cited passages states the transport of an affinoid domain of a
scalar extension along a field isomorphism back to the original space
or the commuting square proved here; they are derived from the tower
and unit comparisons of scalar extension, the preservation of domain
embeddings by scalar extension and the normalization of probes in the
Library. The manuscript is the literature entry
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`
(folder SHA-256
`e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`, PDF
SHA-256
`91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`).
