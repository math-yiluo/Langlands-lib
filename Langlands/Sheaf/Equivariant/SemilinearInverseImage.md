# Quasi-étale and étale inverse image for a semilinear action

Let `G` be a group with a topology and `X : SemilinearGSpace G`: a
Hausdorff object of `SpaceOverField` with an action of `G` by automorphisms,
which may act on the ground field, satisfying the affinoid tests of
`IsContinuousSemilinearAction` at the identity of `G`. The constructions
do not use compatibility of the topology of `G` with its group structure.
Forgetting the action on an equivariant test arrow gives a test object
over the underlying space of `X`. Its automorphisms act on sections by
pullback along the inverse group elements, and equivariant maps of test
objects commute with these actions (`semilinearNaturalAction`).

## Inverse image

The module-valued functors `semilinearQuasiEtaleInverseImage` and
`semilinearEtaleInverseImage` go from sheaves on the equivariant site to
sheaves on the twisted site of the underlying space. Each is
`NaturalAction.sheafInverseImageFunctor` for `semilinearNaturalAction`, the
composite of four steps. Take the underlying presheaf of a sheaf on the
equivariant site. Pull it back along the opposite of the projection from the
product of the equivariant site with `SingleObj Gᵐᵒᵖ`, which gives it the
trivial action of `G`. Left Kan extend along the opposite of the inflation
functor of the natural action, whose arrows carry the group labels. Sheafify
on the twisted site. By `semilinearNaturalAction_twist` the arrow of the
natural action for `g` has twist `g⁻¹`, and
`NaturalAction.inverseImagePresheafObjIsoUntwistedColimit` identifies the
value of the Kan extension at an ordinary test object `U` with the colimit,
over the opposite of the category of arrows of the ordinary site from `U`
to the underlying objects of equivariant test objects, of the values of the
sheaf at those equivariant objects. Section 1.2 of the source takes its
colimit over the opposite of the category \(C(U/X(G))\) of morphisms
\(U \to V(G)\) over \(X(G)\), with \(V\) quasi-étale (resp. étale) over
\(X\), and its standing scope (§1.1) has only Hausdorff spaces. For the
Hausdorff tests of the manuscript, and after identifying isomorphic ground
fields (the ordinary sites of the Library contain every arrow of
`SpaceOverField` isomorphic to a fixed-field test arrow), the untwisted
comma category models the opposite of \(C(U/X(G))\). The ordinary
over-categories of the Library also contain test objects whose underlying
spaces are not Hausdorff, which lie outside that scope; the identification
is made for both functors only in this sense.

Both functors are defined without further hypotheses. The coefficient ring `R` and the modules lie in the universe
`max (u + 1) (v + 1) z uR`, which contains the varying-field category and
the acting group; `semilinearInflation_hasLeftKanExtension` and
`semilinearTwisted_hasSheafify` give the pointwise colimits and the
sheafification in that universe.

## Invariant sections and the adjunction

The right adjoints `semilinearQuasiEtaleInvariantSheaf` and
`semilinearEtaleInvariantSheaf` and the adjunctions
`semilinearQuasiEtaleInverseImageAdjunction` and
`semilinearEtaleInverseImageAdjunction` take a hypothesis `hX`:
`HasImagePullbacks` for the functor `SemilinearGSpace.forgetOver` that
forgets the action on equivariant test arrows of the given class. It says
that every cospan of equivariant test objects is completed to a commutative
square whose image among the ordinary test objects is a pullback square.
This module does not prove the hypothesis. For a sheaf \(F\) on the twisted
site, the right adjoint takes an equivariant test object \(U(G)\) to the
invariants \(F(U)^G\) for the action above.

Under `hX`, `semilinearToQuasiEtaleSite_isContinuous` and
`semilinearToEtaleSite_isContinuous` show that the forgetful functor is
continuous, by `HasImagePullbacks.isContinuous`. The generating equivariant
coverings are the families whose underlying families generate a covering
sieve of `varyingFieldQuasiEtaleTopology` in the quasi-étale case, and the
families that are jointly surjective on points after forgetting the action
in the étale case. The inclusions into the twisted categories are
continuous for the twisted topologies. Composition gives continuity of
`semilinearToTwisted`, and the inverse-image adjunction for a natural
action (`NaturalAction.sheafInverseImageAdjunction`) then restricts to the
sheaf categories.

## Sources and scope

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript, §1.1, printed and PDF pp. 1–3, allows actions on
the ground field, assumes all spaces Hausdorff and all groups topological
groups acting continuously, and defines the morphism \(b\) that forgets the
action. Section 1.2, p. 3, describes its inverse image by sheafification of
a colimit. The proof of Theorem 1.4.2, A.3–A.4 and B.2, pp. 8–9, describes
the action and the invariant sections used in the adjunctions. The source
works with sheaves of sets and of abelian groups; the functors here are for
sheaves of modules over a commutative ring. Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.

The quasi-étale coverings are those of `varyingFieldQuasiEtaleTopology`,
the compact Hausdorff probe test of `GroundFieldChangingQuasiEtaleSite`: a
sieve covers when its pullback to every compact Hausdorff test object
contains a finite family from compact Hausdorff objects that is jointly
surjective on points. This test is a construction of the Library. The
covering rule of the source is that of Berkovich, *Vanishing cycles for
formal schemes*, Invent. Math. 115 (1994), §3, printed p. 544 (PDF p. 6):
each point has a neighbourhood that is a finite union of images of affinoid
domains of the covering objects. Literature ID
`berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`.

The Library relates the two rules through normalization and saturation of
the ordinary sites. On a Hausdorff object of the saturated fixed-field
`QuasiEtaleSite`, `compactProbeQuasiEtaleHausdorffComparison` shows that a
sieve satisfies the compact-probe test of `compactProbeQuasiEtaleTopology`
exactly when, for every point, there is a finite family of chart images
along arrows of the sieve whose union is a neighbourhood of that point.
The charts are those of the chosen presentations. The topology
`fixedFieldCompactProbeTopology` on the compatible fixed-field quasi-étale
tests is induced from that topology along saturation, an equivalence, and
`fixedFieldSaturationQuasiEtale_isDenseSubsite` shows that saturation
preserves and reflects covering sieves. Given
`GroundFieldExtensionEtaleStatement`, proved in the Library as
`SaturatedAtlasPresentation.groundFieldExtensionEtale`,
`fixedFieldQuasiEtaleInclusion_isDenseSubsite` does the same for the
inclusion of the fixed-field tests into `varyingFieldQuasiEtaleTopology`.
That inclusion is an equivalence. Both equivalences keep the underlying
topological spaces, so every Hausdorff object of the varying-field site is
isomorphic to the image of a Hausdorff fixed-field test, and the
chart-neighbourhood comparison applies to the transported sieve on its
saturation. The Library does not state this
composite as a single theorem. The semilinear functors of this module are
built on the compact-probe topology and use none of these comparisons.
