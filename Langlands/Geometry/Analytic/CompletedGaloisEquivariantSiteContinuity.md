# Continuity of completed scalar extension on étale sites

All declarations are in the namespace `Langlands.Analytic.SpaceOverField`.
The module gives the Hausdorff test objects over a fixed field their
topology of jointly surjective families and proves that completed scalar
extension of étale test objects, with the absolute Galois action, is a
continuous functor of sites.

## The jointly surjective topology over a fixed field

Setting of this section: `K : CompleteUltrametricField.{u}` is any complete
ultrametric normed field with carrier in universe `u`; `P` is any morphism
property of the saturated presentations
`SaturatedAtlasPresentation.LocalizedCategory.{u, max u v, max u v}` over
`K`; and `X` is an object of the full subcategory
`fixedFieldHausdorffProperty K` of the compatible analytic presentations
over `K` whose underlying topological space is Hausdorff. The category
`FixedFieldHausdorffSite P X` (module `CompletedGaloisEquivariantSite`)
consists of the arrows `U ⟶ X` between Hausdorff objects whose saturation
has `P`, with all commuting triangles over `X`.

- `fixedFieldHausdorffPoints P X` is the functor from
  `FixedFieldHausdorffSite P X` to `Type (max u v)` sending a test object
  `U ⟶ X` to the set of points of the underlying space of `U`, and a
  triangle to its map of points.
- `fixedFieldHausdorffPrecoverage P X` consists of the families
  \(\{f_i : U_i \to U\}\) of the site that are jointly surjective on these
  points: \(U = \bigcup_i f_i(U_i)\).
- `fixedFieldHausdorffTopology P X` is the Grothendieck topology generated
  by this precoverage.

For `P` the étale property `SaturatedAtlasPresentation.etale` this is the
étale topology of Berkovich on the étale morphisms `U ⟶ X` with Hausdorff
source. The three definitions are stated for every `P`; the theorems below
use only the étale property.

## Pullbacks of étale test objects

Setting of this section: `K` and `X` as above, and `P` the étale property.

`FixedFieldHausdorffSite.etale_left f`: for a morphism `f : V ⟶ U` of
`FixedFieldHausdorffSite etale X`, the saturation of its underlying arrow
`f.left.hom` is étale. The saturations of the structure arrows of `U` and
`V` are étale and the triangle commutes, so this is right cancellation for
étale morphisms, the second part of
`SaturatedAtlasPresentation.localizedEtaleStability`.

`FixedFieldHausdorffSite.exists_etalePullback f g`: for morphisms
`f : V ⟶ U` and `g : W ⟶ U` of `FixedFieldHausdorffSite etale X` there are
an object `P` of the site and morphisms `p₁ : P ⟶ V`, `p₂ : P ⟶ W` with
`p₁ ≫ f = p₂ ≫ g` whose underlying arrows form a pullback square
`IsPullback p₁.left.hom p₂.left.hom f.left.hom g.left.hom` in
`K.CompatibleAnalyticCategory`.

Proof. The saturation of `f` is étale by `etale_left`.
`SaturatedAtlasPresentation.localizedEtalePullbackBaseChange` gives a
pullback of the saturated cospan in the category of saturated
presentations, with étale projection to the saturation of `W`. The inverse
of the saturation equivalence
`CompatibleAtlasPresentation.localizedSaturationEquivalence` and its counit
carry the vertex and the two projections back to
`K.CompatibleAnalyticCategory`; saturation is fully faithful, so the
resulting square commutes and is a pullback (`IsPullback.of_map`). The
vertex is Hausdorff: the saturations of `V` and `W` have Hausdorff
underlying spaces, an étale morphism is quasi-étale, and
`SaturatedAtlasPresentation.hasCompactPairPreimages_of_quasiEtale` shows
that a pullback with Hausdorff factors and a quasi-étale leg is Hausdorff;
`hausdorffCompatibleProperty_saturationInverse` transfers this across the
equivalence. The structure arrow of the vertex is its projection to `W`
followed by the structure arrow of `W`. Its saturation is étale, as a
composite of étale morphisms preceded by the counit isomorphism. The two
projections are triangles over `X` because `f` and `g` are.

## Completed scalar extension

Setting of this section: `p` is a prime, and `F : Type u` is a complete
ultrametric normed field that is a finite-dimensional normed
\(\mathbf Q_p\)-algebra. Write \(C\) for `Completed p F`, the completion of
an algebraic closure of `F`, and `completedFieldEmbedding p F` for the
embedding of `F` in \(C\). `X` is a Hausdorff compatible analytic
presentation over `F`, an object of
`(fixedFieldHausdorffProperty.{u, v} (of F)).FullSubcategory`. The
hypothesis `hE : GroundFieldExtensionEtaleStatement.{u, u, max u v}` says
that extension of a complete ultrametric ground field preserves the étale
and quasi-étale properties; this module does not prove it, and the Library
proves it as `SaturatedAtlasPresentation.groundFieldExtensionEtale`. It is
an argument of the functor
`completedGaloisEtaleExtension p F hE X` of the module
`CompletedGaloisEquivariantSite`, which sends an étale test object `U ⟶ X`
to its scalar extension to \(C\) with the action of the absolute Galois
group `Field.absoluteGaloisGroup F`, an object of
`SemilinearEquivariantEtaleSite` over
`(completedGaloisSemilinearExtension p F).obj X`. The topology
`semilinearEquivariantEtaleTopology` on the target is generated by
`semilinearEquivariantEtalePrecoverage`: the families of equivariant étale
test objects that are jointly surjective on points after forgetting the
actions.

All three theorems take exactly `p`, `F`, `hE` and `X`.

`completedGaloisEtaleExtension_precoverage_le`: the functor sends every
family of `fixedFieldHausdorffPrecoverage etale X` to a family of
`semilinearEquivariantEtalePrecoverage`. Proof. Let
\(\{f_i : U_i \to U\}\) be jointly surjective and let `x` be a point of the
scalar extension of `U`. Its projection to `U`
(`localizedExtendProjection`) is the image of a point `y` of some
\(U_i\). `CompleteUltrametricField.exists_localizedExtendPoint` gives a
point of the scalar extension of \(U_i\) over `y` and `x`. After
forgetting the action, the map of points of the image of \(f_i\) is the
map of underlying spaces of the scalar extension of \(f_i\)
(`underlyingSpaceFunctor_map_fixedFieldAnalyticInclusion`), so `x` is in
its image.

`completedGaloisEtaleExtension_hasImagePullbacks`:
`Langlands.Sheaf.HasImagePullbacks (completedGaloisEtaleExtension p F hE X)`,
that is, every cospan of étale test objects over `X` has a commutative
square over it whose image is a pullback square of equivariant test
objects. Proof. Take the square of `exists_etalePullback`. The functor from
`SemilinearEquivariantEtaleSite` to `SpaceOverField` that forgets the
arrow property, the base and the action is faithful and reflects pullback
squares: forgetting the arrow property is fully faithful, the forgetful
functor of an over category creates connected limits, the Hausdorff
actions satisfying the continuity tests form a full subcategory of all
actions on objects of `SpaceOverField`, and forgetting an action reflects
limits. Under this functor the image square becomes
the image, under the inclusion of the fibre of `SpaceOverField` over
\(C\), of the scalar extension of the underlying fixed-field pullback
square. Its leg, the scalar extension of `f`, has quasi-étale saturation by
`etale_left`, `hE` and
`CompleteUltrametricField.localizedExtend_etale_quasiEtale`. Scalar
extension preserves the pullback by
`CompleteUltrametricField.localizedExtend_isPullback_of_quasiEtale`, and
the fibre inclusion preserves the extended pullback by
`fibreInclusion_isPullback_of_quasiEtale`.

`completedGaloisEtaleExtension_isContinuous`: the functor
`completedGaloisEtaleExtension p F hE X` is continuous from
`fixedFieldHausdorffTopology etale X` to
`semilinearEquivariantEtaleTopology` of the lifted extension of `X`; that
is, precomposition with it sends sheaves to sheaves. This is
`Langlands.Sheaf.HasImagePullbacks.isContinuous` applied to the two
preceding theorems.

## Scope

The module proves continuity. It does not prove that the functor is
representably flat, constructs no functor on sheaf categories, and makes no
statement for the quasi-étale functor `completedGaloisQuasiEtaleExtension`.
It does not compare `fixedFieldHausdorffTopology etale X` with the topology
on the étale test objects with arbitrary source
(`fixedFieldEtalePrecoverage` in `FixedFieldEtaleComparison`).

## Sources

Berkovich, *Étale cohomology for non-Archimedean analytic spaces*, Publ.
Math. IHÉS 78 (1993), §4.1, printed p. 82 (PDF p. 79): the étale topology
on the category of étale morphisms `U → X` is generated by the families
\(\{U_i \to U\}\) with \(U = \bigcup_i f_i(U_i)\). Section 1.4, printed
pp. 29–30 (PDF pp. 26–27), has fibre products and ground field extension,
and Corollary 3.3.8, printed p. 63 (PDF p. 60), the preservation of étale
morphisms by ground field extension. Literature ID
`berkovich-1993-etale-cohomology`, SHA-256
`06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`.

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript, §1.1, printed and PDF pp. 1–2, assumes all
analytic spaces Hausdorff, and §1.2, p. 3, defines the étale topology of a
space with group action by the families that are étale coverings after
forgetting the action. It states there that a morphism
\(X'(G') \to X(G)\) gives a morphism of étale sites "in the evident way",
without proof; here the morphism is that of the scalar extension to \(C\)
with its Galois action to `X` with the trivial group, as in Example
1.2.1(ii), pp. 3–4. The continuity proved here is derived from the pullback
and point-lifting results of the Library named above. The equivalence of
topoi asserted in Example 1.2.1(ii) is a separate assertion and is not made
here. Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
