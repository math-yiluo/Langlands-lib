# Factoring saturated chart tests through original target charts

## Setting

`K` and `L` are complete ultrametric fields in universe `u`, and
`e : K ⟶ L` is a morphism of `CompleteUltrametricField.{u}`, a
norm-preserving ring homomorphism. `A` is an object of
`K.CompatibleCategory.{u, v}` and `B` an object of
`L.CompatibleCategory.{u, v}`, compatible affinoid atlas presentations
over `K` and over `L`. `compatibleExtend e` is scalar extension of
compatible presentations along `e`, and
`f : B ⟶ (compatibleExtend e).obj A` is a compatible strong map over
`L`. The atlas of `(compatibleExtend e).obj A` is indexed by the index
set of the atlas of `A`, and the range of its chart `j` is the preimage
under the projection to the space of `A` of the range of the chart `j`
of `A` (`IndexedAffinoidAtlas.GroundFieldExtension.range_chart`). No
Hausdorff or compactness assumption is made.

Write `Q` for the localization functor on compatible presentations. The
ambient objects are `withField K (Q.obj A)` and `withField L (Q.obj B)`
in `SpaceOverField`, the category of analytic spaces over varying
fields; an arrow of `SpaceOverField` has a field map from the field of
its target to the field of its source. `homMk e (Q.map f)` is the arrow
from `withField L (Q.obj B)` to `withField K (Q.obj A)` with field map
`e` and analytic component `Q.map f`.

The index set of the saturated atlas of `A` consists of the subsets of
the space of `A` that are affinoid domains in some chart, and
`originalSaturatedIndex j` is the range of the original chart `j`. For
an index `i` of the saturated atlas of `B`, `saturatedChartTest B i` is
the affinoid test of `withField L (Q.obj B)` of
`AffinoidTestSectionValues`: its greatest-chart presentation is that of
the normalized chart probe `saturatedChartProbe B i` and its arrow
`map` is the arrow of that probe. `saturatedChartStrongInclusion B i`
is the compatible strong map from the presentation of that probe to `B`
whose image under `Q` is the probe inclusion.

## Declarations

`AffinoidTestSections.factorChartTestThroughOriginal A e f i`, for an
index `i` of the saturated atlas of `B`, is a dependent pair of an index
`j` of the atlas of `A` and an arrow `g` of `SpaceOverField` from the
space of `saturatedChartTest B i` to the space of
`saturatedChartTest A (originalSaturatedIndex j)` with

`g ≫ (saturatedChartTest A (originalSaturatedIndex j)).map = (saturatedChartTest B i).map ≫ homMk e (Q.map f)`.

It is defined by `Classical.choice` from the existence of such a pair,
which is proved as follows.

1. Let `k` be the original chart of `B` chosen as parent of the
   saturated chart `i`; the range of the strong inclusion `p` of the
   chart probe of `B` at `i` is the range of the saturated chart `i`,
   which lies in the range of the chart `k`.
2. The strong map `f` sends the range of the chart `k` into the range of
   some chart `j` of the extended atlas (`f.target_exists k`). Let `q`
   be the strong inclusion of the chart probe of `A` at
   `originalSaturatedIndex j`.
3. A private lemma proves that `q` is a domain embedding: it is the
   original restriction of the composite of the saturation isomorphism
   of the chart domain with the inclusion of that analytic domain of the
   saturation, and both are domain embeddings. Its range is the range of
   the chart `j` of `A`.
4. The scalar extension `qL` of `q` is a domain embedding
   (`compatibleMap_isDomainEmbedding`), and its range is the preimage
   of the range of `q` under the projection
   (`compatibleMap_range_domainEmbedding`), which is the range of the
   chart `j` of the extended atlas. Hence the range of
   `p ≫ f` lies in the range of `qL`.
5. A private lemma lifts a strong map `C ⟶ B'` whose range lies in the
   range of a domain embedding `A' ⟶ B'` over `L` to an arrow
   `Q.obj C ⟶ Q.obj A'` of the localized category: it saturates both
   maps, forms the strong image domain of the saturated embedding with
   its isomorphism, applies `exists_localizedDomainLift`, and takes the
   preimage under the localized saturation functor, which is fully
   faithful. Applied to `p ≫ f` and `qL`, it gives `g₀` with
   `g₀ ≫ Q.map qL = Q.map (p ≫ f)`.
6. The arrow is `homMk e g₀`. The displayed equation follows from
   `localizationFunctor_map_saturatedChartStrongInclusion` for `A` and
   `B` and the composition rules `homMk_comp_fixedField` and
   `fixedField_comp_homMk` of arrows with field map `e`.

## Scope

The module constructs one factorization for each saturated chart of
`B`, by choice; it proves neither its uniqueness nor any compatibility
of the choices for different charts. The chart of `A` is an original
chart, reached through the saturated index of its range. Only the
existence of the lift in step 5 is used and stated.

## Source

V. G. Berkovich, *Étale cohomology for non-Archimedean analytic
spaces*, Publ. Math. IHÉS 78 (1993), Definition 1.2.7, printed p. 18
(PDF p. 15), defines a strong morphism by a continuous map sending each
member of the source net into some member of the target net, with
compatible morphisms of affinoid spaces; step 2 is this condition.
Definition 1.3.1 and the following paragraph, printed p. 23 (PDF
p. 20), define analytic domains and state that a morphism into the
ambient space with image in an analytic domain factors uniquely through
the domain; step 5 is the existence part of this factorization for the
Library's domain embeddings. §1.4, printed p. 30 (PDF p. 27), describes
the ground field extension functor `X ↦ X ⊗̂ K` with its map
`X ⊗̂ K → X` for an extension `K` of a fixed field `k`. V. G. Berkovich,
*Étale equivariant sheaves on p-adic analytic spaces*, unfinished
manuscript (1995–1996), §1.1, p. 1, defines the category of analytic
spaces over varying fields, whose morphisms `(K, Y) → (k, X)` are pairs
of an isometric embedding `k ↪ K` and a morphism `Y → X ⊗̂_k K`; the
arrow `homMk e (Q.map f)` and the factorization `g` are arrows of this
kind.

The cited passages do not state the factorization of chart tests
through original charts, nor that the range of the scalar extension of
a domain embedding is the preimage of its range. The construction is
derived from these definitions and the Library's results on domain
embeddings, their scalar extension and strong domain images.
