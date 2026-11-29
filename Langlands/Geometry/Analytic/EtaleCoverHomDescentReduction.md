# The étale Hom sheaf from descent along jointly surjective étale families

All declarations are in the namespace
`Langlands.Analytic.SaturatedAtlasPresentation`. The field `K` is a complete
ultrametric normed field, possibly with the trivial norm. Analytic spaces are the
objects of `LocalizedCategory.{u, v, v} (K := K)`.

## `EtaleCoverHomDescentStatement`

`EtaleCoverHomDescentStatement.{u, v, w} : Prop` is the existence half of
descent of analytic morphisms along étale coverings. For every such field `K`,
analytic spaces `S` and `T`, a family `q j : U j ⟶ S` indexed by `ι : Type w`
of étale morphisms (`etale`) that is jointly surjective on the points of
`localizedSpaceFunctor`, and morphisms `m j : U j ⟶ T` such that
`a ≫ m j = b ≫ m k` whenever `a : P ⟶ U j` and `b : P ⟶ U k` satisfy
`a ≫ q j = b ≫ q k`, there is `l : S ⟶ T` with `q j ≫ l = m j` for all `j`.

The kernel-pair condition uses all pairs of morphisms with a common composite
to `S`. The descent statement gives existence, and `etaleCoverHomExt`
(module `EtaleCoverHomExt`) gives uniqueness.

This formulation comes from restricting `Hom(-, T)` to the étale coverings
`{fᵢ : Uᵢ → U}` with `U = ⋃ fᵢ(Uᵢ)` in Berkovich, *Étale cohomology for
non-Archimedean analytic spaces* (1993), §4.1, printed p. 82
(registered as `berkovich-1993-etale-cohomology`).

## Results

The proofs use `EtaleSite.etale_left` (module `EtalePretopology`): the
underlying morphism `f.left` of every morphism `f` of `EtaleSite X` is étale.

- In `EtaleSite.ofEtale` and `EtaleSite.ofEtaleHom`, an étale morphism `p` into
  `U.left`, for `U` in `EtaleSite X`, gives the object `p ≫ U.hom` of the site
  and the site morphism `p` to `U` (étaleness of the composite is
  `etale_comp`).
- `EtaleSite.pullback_generate_jointlySurjective` shows that every point of `V`
  lies in the image of an arrow of `(Sieve.generate R).pullback f` for an étale
  covering `R ∈ etalePrecoverage X U` and a site morphism `f : V ⟶ U`.
- Given `EtaleCoverHomDescentStatement.{u, v, v}`,
  `isSheafFor_etaleHom_of_jointlySurjective` proves `Presieve.IsSheafFor` for
  the presheaf `(MorphismProperty.Over.forget _ _ X ⋙ Over.forget X).op ⋙
  yoneda.obj T` on every sieve of `EtaleSite X` whose arrows are jointly
  surjective on points.
- `etaleHomSheaf_of_etaleCoverHomDescent` proves the implication
  `EtaleCoverHomDescentStatement.{u, v, v} → EtaleHomSheafStatement.{u, v}`.

## Proofs

`EtaleSite.pullback_generate_jointlySurjective`. Write `y` for a point of `V`.
Joint surjectivity of `R` gives an arrow `g : W ⟶ U` of `R` and a point `w` of
`W` over the image of `y` in `U`. Since `g.left` is étale,
`localizedEtalePullbackBaseChange` gives a pullback square of `g.left` and
`f.left` whose projection `β` to `V.left` is étale. The object `β ≫ V.hom` of
the site maps to `V` by `β`, and `β ≫ f` factors through `g` by the other
projection, so it lies in the pulled back sieve.
`exists_point_of_isPullback_of_etale` lifts the pair of points `(w, y)` to the
pullback, so `y` is in the image of `β`.

`isSheafFor_etaleHom_of_jointlySurjective`. Let `x` be a compatible family on
a jointly surjective sieve `S` of `U`. For each point `s` of `U` choose an
arrow `f s : V s ⟶ U` of `S` whose image contains `s`. The morphisms
`q s = (f s).left` are étale and jointly surjective. Put `m s = x (f s)`.
For the kernel-pair condition, take the pullback of `q j` and `q k`
using `localizedEtalePullbackBaseChange`. Its second projection is étale, so
the pullback defines an object of the site with two site morphisms to `V j`
and `V k`. Compatibility of `x` gives equality of the two composites with
`m j` and `m k`. Any pair `a`, `b` with `a ≫ q j = b ≫ q k` factors through this
pullback. The statement then gives `l` with `q s ≫ l = m s`. To see that `l`
is an amalgamation, fix an arrow `g : Y ⟶ U` of `S` and pull each `q s` back
along `g.left`. The étale projections `β s` to `Y.left` are jointly surjective
by `exists_point_of_isPullback_of_etale`, and compatibility of `x` on each
pullback gives `β s ≫ g.left ≫ l = β s ≫ x g`. Applying `etaleCoverHomExt` gives
`g.left ≫ l = x g`. Uniqueness of the amalgamation follows from `etaleCoverHomExt` for
the family `q`.

`etaleHomSheaf_of_etaleCoverHomDescent`. By `isSheaf_etaleTopology_iff` (module
`EtaleSite`) it suffices to check `Presieve.IsSheafFor` for the sieves
`(Sieve.generate R).pullback f` with `R` an étale covering. These are jointly
surjective by `EtaleSite.pullback_generate_jointlySurjective`.
