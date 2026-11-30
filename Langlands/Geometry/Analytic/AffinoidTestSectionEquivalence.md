# Equivalence of chart sections and affinoid test sections

## Setting

`K` is a complete ultrametric field in universe `u` and `A` an object of
`K.CompatibleCategory.{u, v}`, a compatible affinoid atlas presentation
over `K`. Write `Q` for the localization functor on compatible
presentations and `X = withField K (Q.obj A)` for the ambient object of
`SpaceOverField.{u, v}`, the category of analytic spaces over varying
complete ultrametric fields; an arrow of `SpaceOverField` has a field
map from the field of its target to the field of its source and an
analytic component into the scalar extension of its target along that
map.

`A.presentation.atlas.ChartSections` is the ring of chart sections of
the atlas of `A`: families of elements of the chart algebras compatible
with the restriction homomorphisms between nested charts. It is the
ring `ChartSections X` of `GroundFieldChangingChartSections`.
`AffinoidTestSections X` (module `AffinoidTestSections`) is the ring of
families assigning to every affinoid test `P` of `X` an element of the
algebra of the greatest chart of `P`, compatibly with the
field-changing pullbacks along all arrows of tests over `X`. A test has
its own ground field, a greatest-chart presentation over it and an
arrow to `X` in `SpaceOverField`.

The module `AffinoidTestSectionComparison` defines the ring
homomorphisms `ofChartSections : ChartSections X →+* AffinoidTestSections X`,
which pulls a chart section back along the arrow of each test and takes
its component at the greatest chart, and
`toChartSections A : AffinoidTestSections X →+* A.presentation.atlas.ChartSections`,
which takes the values on the tests `saturatedChartTest A i` of all
charts `i` of the saturated atlas of `A` and restricts this family to
the original atlas. It proves
`toChartSections A (ofChartSections s) = s` for every chart section
`s`. The saturated atlas has a chart for every affinoid domain of a
chart of `A`; `originalSaturatedIndex j` is its index for the range of
the original chart `j`.

No Hausdorff or compactness assumption is made.

## Declarations

`ext_of_originalChartTests A h` takes affinoid test sections `s` and
`t` of `X` and the hypothesis `h` that, for every index `j` of the
atlas of `A`,

`eval (saturatedChartTest A (originalSaturatedIndex j)) s = eval (saturatedChartTest A (originalSaturatedIndex j)) t`.

It proves `s = t`. Fix a test `P` of `X` with ground field `L`; the
proof shows `eval P s = eval P t`.

1. Let `e : K ⟶ L` be the field map of `P.map`. Its analytic component
   is an arrow of the localized category from `Q.obj` of the
   presentation of `P` to `Q.obj ((compatibleExtend e).obj A)`.
   `rightFractionRepresentative` (module `CompatibleLocalizedFractions`)
   writes it as a right fraction: a compatible presentation `B` over
   `L`, a quasi-isomorphism `r.s` from `B` to the presentation of `P`
   and a compatible strong map `r.f : B ⟶ (compatibleExtend e).obj A`
   with `Q.map r.s ≫ (analytic component of P.map) = Q.map r.f`.
2. The image of `localizedQuasiIso r.s` under the fixed-field inclusion
   `fixedFieldAnalyticInclusion L` is an isomorphism `d` from
   `withField L (Q.obj B)` to the space of `P`. With
   `f = homMk e (Q.map r.f)`, the rule `fixedField_comp_homMk` and the
   fraction equation give `d.hom ≫ P.map = f`.
3. For every test section `w` of `X`, `pullback P.map w` is
   `ofChartSections` of the chart section of the greatest-chart atlas
   of `P` determined by `eval P w` (a private lemma, using
   `ofChartSections_ofGreatestChart` and `topAlgebraEquiv`). With
   `pullback_comp` and `pullback_ofChartSections`, `pullback f w` is
   `ofChartSections` of the chart section
   `ChartSections.pullback d.hom (E.symm (eval P w))` of `B`, where `E`
   is `greatestChartEquiv` of the atlas of `P`.
4. Let `i` be an index of the saturated atlas of `B`. By
   `eval_saturatedChartTest_ofChartSections` for `B`, step 3 and
   `eval_pullback`, the component at `i` of
   `saturationEquiv.symm (ChartSections.pullback d.hom (E.symm (eval P w)))`
   is the value of `w` on the test `p` with the presentation of
   `saturatedChartTest B i` and the arrow
   `(saturatedChartTest B i).map ≫ f`.
5. `factorChartTestThroughOriginal A e r.f i` (module
   `AffinoidTestChartFactorization`) gives an index `j` of the atlas of
   `A` and an arrow of tests `g` from `p` to
   `q = saturatedChartTest A (originalSaturatedIndex j)`. By `eval_comp`
   the value of `w` on `p` is the field-changing pullback along `g` of
   its value on `q`, so the hypothesis `h` at `j` gives equal values of
   `s` and `t` on `p`.
6. By step 4 and `ChartSections.ext` after `saturationEquiv.symm`, the
   chart sections `ChartSections.pullback d.hom (E.symm (eval P s))` and
   `ChartSections.pullback d.hom (E.symm (eval P t))` are equal. The
   pullback of chart sections along the isomorphism `d` is injective,
   because `ChartSections.pullback d.inv` is a left inverse by
   `ChartSections.pullback_comp` and `ChartSections.pullback_id`, and
   `E.symm` is injective. Hence `eval P s = eval P t`.

`eval_saturatedChartTest_toChartSections A i s`, for an index `i` of
the saturated atlas of `A` and a test section `s` of `X`, proves that
the component at `i` of `saturationEquiv.symm (toChartSections A s)`
equals `eval (saturatedChartTest A i) s`. The map `toChartSections A`
applies `restrictSaturation`, the underlying map of `saturationEquiv`,
to the saturated family `i ↦ eval (saturatedChartTest A i) s`, and
`saturationEquiv.symm` undoes it.

`ofChartSections_toChartSections A s` proves, for every test section
`s` of `X`,

`ofChartSections (toChartSections A s) = s`.

By `ext_of_originalChartTests` it suffices to compare values on the
tests of the original charts. There the value of the left side is the
component of `saturationEquiv.symm (toChartSections A s)`
(`eval_saturatedChartTest_ofChartSections`), which is the value of `s`
by the preceding theorem.

`chartSectionEquiv A` is the ring isomorphism

`A.presentation.atlas.ChartSections ≃+* AffinoidTestSections X`

whose forward map is `ofChartSections` and whose inverse is
`toChartSections A`. The two inverse identities are
`toChartSections_ofChartSections` of `AffinoidTestSectionComparison` and
`ofChartSections_toChartSections`.

## Scope

The equivalence is proved for the ambient objects
`withField K (Q.obj A)` of compatible presentations. It is a ring
isomorphism; no norm or topology on either ring is considered. The
module does not compare these rings with sections of a structural sheaf
or of a sheaf on a site, and does not state naturality of
`chartSectionEquiv` in `A`. The factorizations of step 5 are chosen
separately for each saturated chart; only their existence is used.

## Source

V. G. Berkovich, *Étale cohomology for non-Archimedean analytic
spaces*, Publ. Math. IHÉS 78 (1993), Definition 1.2.3, printed p. 16
(PDF p. 13), defines an affinoid atlas with its bounded homomorphisms
for nested members of the net; a chart section is a family compatible
with these homomorphisms. Proposition 1.2.6 and its proof, printed
pp. 17–18 (PDF pp. 14–15), enlarge the atlas by the affinoid domains
contained in a member of the net; this is the saturated atlas.
Definition 1.2.9, printed p. 19 (PDF p. 16), defines
quasi-isomorphisms; Proposition 1.2.10 on the same page states that they
admit a calculus of right fractions, and the paragraph after its proof,
printed p. 20 (PDF p. 17), defines the category of analytic spaces as
the category of fractions with respect to quasi-isomorphisms. Steps 1
and 2 use this description of morphisms. In §1.3, printed p. 25 (PDF
p. 22), the structural sheaf is obtained from morphisms to the affine
line, with `Hom(X, A¹) = 𝒜` for an affinoid space `X = ℳ(𝒜)`. §1.4,
printed p. 30 (PDF p. 27), describes the ground field extension functor
`X ↦ X ⊗̂ K` for an extension `K` of a fixed field `k`. V. G. Berkovich,
*Étale equivariant sheaves on p-adic analytic spaces*, unfinished
manuscript (1995–1996), §1.1, p. 1, defines the category of analytic
spaces over varying fields, whose morphisms `(K, Y) → (k, X)` are pairs
of an isometric embedding `k ↪ K` and a morphism `Y → X ⊗̂_k K`; the
arrows of affinoid tests are arrows of this kind.

The cited passages define neither chart sections as compatible families
on the whole net nor sections as compatible families on affinoid tests,
and state no equivalence between them. The equivalence is derived from
these definitions and the Library's results on right fractions,
saturation of chart sections and factorization of chart tests. The
registered sources are `berkovich-1993-etale-cohomology` (SHA-256
`06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`) and
the manuscript
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`.
