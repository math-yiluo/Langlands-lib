# Local acyclicity under an open immersion of the source

`Langlands.AlgebraicGeometry.locallyAcyclicSourceOpenImmersion` proves
`LocallyAcyclicSourceOpenImmersionStatement`. For an open immersion `j : V ⟶ X`,
a morphism `f : X ⟶ S`, a geometric point `x` of `V` and an abelian étale sheaf `G`
on `X`, local acyclicity of `j ≫ f` relative to `j^* G` at `x` is equivalent to local
acyclicity of `f` relative to `G` at `x ≫ j`. The fiberwise formulation is the
one in [Stacks Project, Definition 59.93.1 (Tag 0GJP)](https://stacks.math.columbia.edu/tag/0GJP).

## Strict localizations and test fibers

The proof uses the isomorphism `Scheme.isIso_strictLocalizationMap_of_isOpenImmersion`
for the model of strict localization built from pointed étale neighbourhoods. It
transfers this isomorphism to `Etale.localAcyclicityStrictMap j x` via
`Scheme.smallStrictHenselizationColimitIso`. The comparison commutes with the
structural maps by `Scheme.smallStrictHenselizationColimitIso_toBase`, and with
evaluation at the geometric point by checking the two ring evaluations on each
colimit leg. These two equations characterize the canonical pointed map by
`Etale.existsUnique_localAcyclicityStrictMap`. The same uniqueness identifies the
map for `j ≫ f` with the composite of the maps for `j` and `f`, after identifying
the two strict henselizations of `S` using the associativity of `x ≫ j ≫ f`.
For corresponding geometric test points of this strict base, `pullback.map`
gives an isomorphism of the varieties of vanishing cycles commuting with their
first projections. The strict localization models use the neighbourhood
construction of [Stacks Project, Lemma 59.33.1 (Tag 04HX)](https://stacks.math.columbia.edu/tag/04HX)
and [Definition 59.33.2 (Tag 03PS)](https://stacks.math.columbia.edu/tag/03PS).

## Cohomology on the test fibers

Let `F` be the coefficient sheaf pulled back to the strict source and `p` the
first projection of a test fiber. The stalk restriction in
`Etale.localAcyclicityAlpha` is an isomorphism. The ring evaluation is local,
so its geometric point lies over the closed point. Its compatibility with the
sections from the pointed neighbourhoods lets
`PointedEtaleSectionCone.isIso_restriction` apply the strictly henselian
global-sections-to-stalk isomorphism and the pullback stalk comparison. The
final factor of `localAcyclicityAlpha` is the global sections of an inverse-image
composition isomorphism. Cancelling these two isomorphisms leaves the
global-sections pullback along `p`, which is an isomorphism exactly when
`Etale.cohomologyMap p F 0` is bijective. In degree `q > 0`,
`Scheme.nonempty_sheafH_extDerivedIso` and `Etale.upperStarComp` identify the
vanishing condition with subsingleton sheaf cohomology in degree `q` of `p^* F`.
The stalk comparisons use the results of [Stacks Project, Lemma 59.55.1 (Tag 03QO)](https://stacks.math.columbia.edu/tag/03QO)
and [Lemma 59.36.2 (Tag 03Q1)](https://stacks.math.columbia.edu/tag/03Q1).

The strict-source isomorphism identifies the coefficient sheaves through
`Etale.upperStarComp` and the commutation with the structural maps. In degree
zero, `Etale.bijective_cohomologyMap_iff_of_iso` changes coefficients and
`Etale.bijective_cohomologyMap_comp_iff` compares the two composites in the
square of fiber projections. Pullback along either scheme isomorphism induces a
bijection on étale cohomology, so the two degree-zero tests are equivalent. In
positive degrees the fiber sheaf comparison and the fiber isomorphism give
equivalences of cohomology groups, so one group is subsingleton exactly when
the other is. The proof
applies this comparison in both directions using the isomorphism of strict
bases to transport the test points. For cohomology invariance see
[Stacks Project, Proposition 59.45.4 (Tag 03SI)](https://stacks.math.columbia.edu/tag/03SI).
