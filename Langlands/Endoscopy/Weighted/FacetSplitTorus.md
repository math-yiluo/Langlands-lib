# A maximal split torus in the apartment of a chart with trivial conjugator

This module supplies the torus part of `Chart.Special` (module
`Langlands.Endoscopy.Weighted.FacetBase`) for charts whose conjugator is trivial, in particular
for the charts of a test pinning at the origin. Here `F` is a nonarchimedean local field,
`K = SeparableClosure F`, and `C : Chart R P` is a chart (module
`Langlands.Endoscopy.Weighted.FacetChart`). It has a group `C.G` over `F` that is affine,
locally of finite type, smooth and connected reductive, a Galois pinning
`C.p : GaloisPinningData F K C.G`, and a geometric conjugator `C.g`. For a `K`-point `h` of the
base-changed pinned torus, `C.point h` is the geometric point `C.g * h' * C.g⁻¹` of `C.G`, where
`h'` is the image of `h` in `C.G` under the base-changed inclusion and
`Lie.affineBaseChangeEquiv`.

## `Chart.exists_largestSplitSubtorus_maximal`

Assume `C.g = 1`, and assume that every `C.p.galoisAction σ` lies in
`C.p.toSplitPinning.basedRootDatumAut`, so that it permutes the simple roots of the chosen base.
Then there are a commutative group `T/F` with `IsAffineHom T.toGrp.X.hom` and a homomorphism
`j : T → C.p.torus` such that:

1. `j` is a largest split subtorus of `C.p.torus` (`IsLargestSplitSubtorus j`);
2. `j ≫ C.p.inclusion` is a maximal split torus of `C.G` (`IsMaximalSplitTorus`);
3. the torus centralizer of `j ≫ C.p.inclusion` lies in the range of `C.p.inclusion`;
4. every geometric point `s` of `T` maps into the chart apartment: there is a `b` with
   `s ≫ (j ≫ C.p.inclusion).hom.hom = C.point b`.

Clauses 2 and 4 are the first two clauses of `Chart.Special` for the torus
`j ≫ C.p.inclusion`, at every point. Clause 3 is the input for comparing conjugation actions on
`T`.

*Proof as implemented.* The pinned torus is affine and locally of finite type
(`GaloisPinningData.isAffine_torus`, `GaloisPinningData.locallyOfFiniteType_torus`). So
`exists_largestSplitSubtorus` gives `T` and `j`. `T` is split, so `T` has affine structure
morphism (`IsSplitTorus.isAffineHom`). `GaloisPinningData.isMaximalSplitTorus_comp` gives
clause 2 and `GaloisPinningData.torusCentralizer_le_range` gives clause 3, with `K/F` Galois.
For clause 4, take `b` to be the point of the base-changed torus corresponding to `s ≫ j` under
`Lie.affineBaseChangeEquiv`. With `C.g = 1`, `C.point b` is the image under
`Lie.affineBaseChangeEquiv` of `b` followed by the base-changed inclusion. A private lemma,
`affineBaseChangeEquiv_comp`, says that `Lie.affineBaseChangeEquiv` takes composition with a
base-changed homomorphism `f_K` to composition with `f`. Its proof is
`baseChangePointsEquiv_comp`. So `C.point b = s ≫ j ≫ C.p.inclusion`.

## `TestPinning.exists_largestSplitSubtorus_maximal`

For a local Levi datum `C : LocalLevi π ρ S`, a test pinning `a : TestPinning C` (module
`Langlands.Endoscopy.Weighted.FacetHyperspecial`), and an expansion
`e : (a.data P).Expansion w`, the four clauses above hold for the chart `e.chart` and the pinning
`a.p`. *Proof.* The chart of `a.data P` has conjugator `1` and pinning `a.p` by definition.
The compatibility `a.compatible : RationalKostant.Compatible π ρ a.p a.L` gives, for every
`σ`, `(a.compatible.pinned σ).based : a.p.galoisAction σ ∈ basedRootDatumAut`. So
`Chart.exists_largestSplitSubtorus_maximal` applies.

## `TestPinning.originalTorus_comp_inclusion`

A local Levi datum `C` carries two Galois pinnings of `C.G`: the pinning `C.P` of the Levi
subgroup, with inclusion `C.i` of the Levi subgroup in `C.G`, and the original pinning `C.Q` of
`C.G`. They are related by the torus isomorphism `C.torus : C.P.torus ≅ C.Q.torus` and
`C.commutes : C.P.inclusion ≫ C.i = groupHom C.torus.hom ≫ C.Q.inclusion`. A test pinning `a`
has its own pinning `a.p`, a map `a.torus` from the base-changed torus of `C.P` to the
base-changed torus of `a.p`, and `a.commutes`, which says that over `K` the base-changed
`C.P.inclusion ≫ C.i` equals `groupHom a.torus ≫ a.p.toSplitPinning.inclusion`.

The theorem states that over `K` the base-changed torus of `C.Q` maps to the base-changed torus
of `a.p` compatibly with the inclusions:

`groupHom ((baseChange (algebraBaseMap F K)).map C.torus.inv ≫ a.torus) ≫
  a.p.toSplitPinning.inclusion = C.Q.toSplitPinning.inclusion`.

*Proof as implemented.* From `C.commutes`, `groupHom C.torus.inv ≫ C.P.inclusion ≫ C.i =
C.Q.inclusion`. Its base change to `K` is the right side, because
`GaloisPinningData.toSplitPinning` takes the inclusion to its base change by definition. Base
change is a functor, so the left side of that base change is the base-changed `C.torus.inv`
followed by the base-changed `C.P.inclusion ≫ C.i`. Rewriting the latter with `a.commutes`
gives the statement.

## `TestPinning.exists_originalSplitTorus`

For a test pinning `a` and an expansion `e : (a.data P).Expansion w`, there are a commutative
group `T/F` with `IsAffineHom T.toGrp.X.hom` and `j : T → C.Q.torus` such that:

1. `j` is a largest split subtorus of `C.Q.torus`;
2. `j ≫ C.Q.inclusion` is a maximal split torus of `C.G`;
3. every geometric point `s` of `T` maps into the apartment of `e.chart`: there is a `b` with
   `s ≫ (j ≫ C.Q.inclusion).hom.hom = e.chart.point b`.

So the maximal split torus comes from the original pinning `C.Q`, while the apartment is that
of the chart of the test pinning `a.p`.

*Proof as implemented.* `exists_largestSplitSubtorus` applied to `C.Q.torus`, which is affine
and locally of finite type, gives `T` and `j`. Clause 2 is
`GaloisPinningData.isMaximalSplitTorus_comp`. Its hypothesis, that every Galois action of `C.Q`
preserves the base, is `(C.ambient.pinned σ).based`. For clause 3, let `τ` be the map of
`TestPinning.originalTorus_comp_inclusion`, and let `b` be the point of the base-changed torus
of `C.Q` corresponding to `s ≫ j` under `Lie.affineBaseChangeEquiv`, followed by `τ`. The chart
`e.chart` has conjugator `1` and pinning `a.p`. So `e.chart.point b` is the image under
`Lie.affineBaseChangeEquiv` of `b` followed by `a.p.toSplitPinning.inclusion`. By
`TestPinning.originalTorus_comp_inclusion`, `τ` followed by this inclusion is the base-changed
`C.Q.inclusion`. The private lemma `affineBaseChangeEquiv_comp` then gives
`e.chart.point b = s ≫ j ≫ C.Q.inclusion`.

## Provenance

This module adds no definitions. Its theorems are derived from the Library results named above
and from the module `Langlands.GroupScheme.Reductive.GaloisPinningMaximalSplit`.
