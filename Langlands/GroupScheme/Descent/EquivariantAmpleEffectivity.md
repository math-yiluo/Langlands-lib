# Effective étale descent of smooth proper groups with an ample equivariant bundle

This module proves effectivity of étale descent data for smooth proper group schemes
that carry an equivariant line bundle which is ample after affine base change. Over an
affine base and an affine cover the effectivity input is the published theorem
`polarizedEtaleRelationEffectivity`; the general case passes to an affine refinement of
the cover and then glues over an affine open cover of the base. An ample equivariant line
bundle is the classical sufficient condition for effectivity of descent of schemes; here
it is combined with the Library's descent constructions for group schemes. The module is
internal derived content.

## Base-change ampleness

`LineBundle.IsBaseChangeAmple f L`, for `f : X ⟶ S` and a line bundle `L` on `X`, says:
for every affine locally noetherian scheme `V`, every `c : V ⟶ S` and every pullback square
`IsPullback g h f c` with `g : X' ⟶ X`, the pullback `g^*L` is ample. The square may be
any pullback square, not only the chosen fibre product.

`LineBundle.IsBaseChangeAmple.pullback` shows that the property passes to base changes:
if `IsPullback g₀ f₀ f c₀`, then `g₀^*L` is base-change ample for `f₀`. A square over
`f₀` pastes with the given one (`IsPullback.paste_horiz`), and the iterated pullback of
`L` is identified with the pullback along the composite by `LineBundle.pullbackComp` and
`IsAmple.of_iso`.

## Solutions

Let `D : Datum p G` be a Čech datum for `p : S ⟶ B` étale and surjective and `G` a
group scheme over `S` with smooth proper structure map.

- `nonempty_schemeSolution_of_affine`: if `B` and `S` are affine and
  `L : EquivariantLineBundle D.etaleRelation` has ample bundle, there is a
  `SchemeSolution D`. The published `polarizedEtaleRelationEffectivity`, applied to
  `D.etaleRelation`, the structure map `G.X.hom` and the cartesian square
  `D.relation_isPullback`, gives `N` over `B` and `q : G.X.left ⟶ N.left` forming a pullback
  square over `p` and invariant under the relation. These are the fields of a scheme
  solution.
- `affineAmpleSolution`: if `B` is affine and locally noetherian and `L.bundle` is
  base-change ample for `G.X.hom`, then `D` has a `Solution`. The published
  `affineEtaleRefinement p` gives an affine `V` with an étale map `V ⟶ S` whose composite
  with `p` is surjective; `V` is locally noetherian, being locally of finite type over `B`.
  On the refined datum `D.refine` the bundle `L` pulls back along the projection of the
  base-changed group (`EquivariantLineBundle.comap`, with relatedness preserved by
  `Datum.Related.reindex_fst`, as `refine` is a reindexing). Its bundle is ample by
  base-change ampleness. The previous item gives a scheme solution of the refined datum,
  `SchemeSolution.solution` makes it a solution, and the published
  `Datum.solutionOfRefinement` recovers a solution of `D`.
- `ampleSolution`: if `B` is locally noetherian and `L.bundle` is base-change ample for
  `G.X.hom`, then `D` has a `Solution`. For each member of the directed affine open cover
  `B.directedAffineCover`, the datum `D.baseChange` carries the pulled-back equivariant
  bundle (again by `comap` and `Datum.Related.reindex_fst`), which is base-change ample
  by `IsBaseChangeAmple.pullback`; `affineAmpleSolution` solves it, and the published
  `LocalSolutionGluing.solution` glues the local solutions.
