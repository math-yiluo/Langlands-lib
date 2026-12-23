# The cameral comparison on a formal disc of the curve

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §4.8, pp. 67–68, compares the regular centralizer `J_a` of a Hitchin
parameter `a` on a curve with its finite type Néron model `J♭_a`. On a formal
disc of the curve this comparison is the local one of §3.8, pp. 48–49. There
the points of `J_a` are described by the root conditions of §2.4 inside the
Weyl-fixed points of the torus over the cameral cover. This module builds,
on a formal disc `d` of the geometric curve, a comparison from the pullback of
the line-twisted centralizer to the fixed Weil group of the cameral algebra
of an arc. It proves the two properties the disc comparison
`IsCameralDiscMap` asks of such a map: the tangent comparison, and
invertibility on points over Laurent series when the discriminant does not
vanish on the arc.

The construction has three steps. A line frame `r` of `D` on the disc turns
the line-twisted centralizer into the untwisted group pulled back along the
coordinates of the disc point. The Library's `Cameral.AffineChart.pointIso`
then identifies the affine points of that pullback with the root points over
the arc `a₀` given by a frame `s` of the cameral torsor. Finally, forgetting
the root condition, changing the base of the fixed functor and applying
`Local.discCoverIso` gives the fixed Weil group of the cameral algebra
`Local.cameralAlgebra (Local.extendArc a₀)`.

## A tangent criterion for restricted tests

The setting is `R → B` with an action `ρ : W →* (B →ₐ[R] B)`, a lattice action
`τ : W →* (X ≃ₗ[ℤ] X)`, an `R`-algebra `S` and a group scheme `G` over
`Spec S`.

- `FixedWeil.tangentComparison_restrict S ρ τ j hinj hlift`: let
  `j : affinePointFunctor G ⟶ AffineWeil.restrictScalars R S ⋙ pointFunctor ρ τ`
  be a comparison into the fixed functor over `R` evaluated on `S`-algebras.
  Suppose `j` is injective on every test (`hinj`). Suppose also that every
  fixed point over the dual numbers of `S` (restricted to `R`) that reduces to
  `1` lies in the image of `j` (`hlift`). Then the composite
  `j ≫ (FixedWeil.baseIso S ρ τ).hom` with the fixed functor of the base
  changed action satisfies `FixedWeil.TangentComparison`. The proof transports
  injectivity and the lifting of dual points along the isomorphism
  `baseIso S ρ τ`, using its naturality for `reduceTest S`.

## Coordinates in a line frame

`h : GroupDilation J δ σ` makes a group scheme `J` over `C` equivariant for
the dilations `δ` of `C` and `σ` of `J`. `L : LineTwist σ D` and
`Q : LineTwist δ D` are line twists by a line bundle `D`, `Z` is a scheme over
the twisted base `Q.bundle`, and `e` is a frame of `D` over `Z`.

- `GroupDilation.coord_total`: the coordinate `h.coord L Q Z (𝟙 _) e g` of a
  point `g` of the twisted group `h.group L Q` is computed by the chart of `L`
  in the frame `e` applied to the total point `h.total L Q Z g`.
- `GroupDilation.coord_bijective`: this coordinate is a bijection from the
  points of `h.group L Q` over `Z` to the points of `J` over the coordinates
  `Q.chart e (𝟙 _ ≫ basePoint Z)` of the base point. For surjectivity, a point
  of `J` over the coordinates of the base point gives a point of the total
  space of `J` over `C`. Its preimage under the chart of `L` lies over the base
  point of `Z` by the equivariance `Dilation.Equivariant.map_chart`.
- `GroupDilation.coordEquiv`: the coordinate as an isomorphism of groups, and
  `GroupDilation.coordEquiv_left` its underlying morphism of schemes.
- `reindexPoints e`: points of a group scheme over `Over.mk f` depend only on
  the morphism `f`; `reindexPoints_left` says the underlying morphism is
  unchanged.

## The disc chart

Now `X` is a curve over a field `k`, `t : Spec K ⟶ Spec k` a geometric point
and `E : Tw.Dilation dl` a toral dilation of a toral twist `Tw` of the root
datum `R` by an étale torsor `ρ`. `D` is a line bundle on `X`, and
`J : CommGroupScheme Tw.base.bundle.left` a commutative group scheme on the
untwisted base. `h : GroupDilation J.toGrp (.ofGm E.baseAction) σ` gives its
line twist `h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)`
on the twisted base `E.twistedBase D`. Finally `a` is a parameter (a morphism
from the curve over `t` to the twisted base), `d : FormalDisc X t` a formal disc
with map `d.map` to the curve over `t`, and `r` a frame of `D` over
`d.toCurve`. All declarations below are in the namespace `DiscChart`.

- `base`: the disc point `d.map ≫ a.left` of the twisted base, over the curve.
- `chart`: its coordinates in the frame `r`, a morphism
  `Over.mk d.toCurve ⟶ Tw.base.bundle`.
- `discGroup`: the base change along `d.map` of the centralizer
  `centralizer X (h.commGroup _ _) a`, a commutative group scheme over
  `Spec (PowerSeries K)`.
- `test L`, `proj L`: an affine test `Spec L` over the disc, regarded over the
  twisted base and over the curve. `base_proj` and `chart_proj` say that its
  base point is `proj L ≫ base` and that the coordinates of that base point in
  the restricted frame are `Spec L ⟶ Spec (PowerSeries K)` followed by `chart`.
  The second is `LineTwist.chart_natural`.
- `untwist L`: the isomorphism from the points of `discGroup` over `L` to the
  points over `L` of the base change of `J` along `chart`. Two base change
  equivalences `baseChangePointsEquiv` (along `d.map` and along `a.left`) give
  points of the line-twisted group over `test L`. `GroupDilation.coordEquiv`
  in the frame `r` restricted to `test L` and `reindexPoints (chart_proj ..)`
  then give points of `J` over `Spec L ⟶ chart`. The inverse of the base change
  equivalence along `chart.left` ends the chain. `untwist_left` computes the
  underlying morphism as the chart of the total point.
- `untwist_natural`: `untwist` commutes with extension of the test algebra
  `L ⟶ L'`. The proof combines `baseChangePointsEquiv_naturality`, the
  restriction of frames `LineFrame.restrict_comp` and `LineTwist.chart_natural`.
- `untwistIso`: the natural isomorphism of affine point functors
  `affinePointFunctor discGroup.toGrp ≅
  affinePointFunctor ((GroupScheme.baseChange chart.left).obj J.toGrp)`.

## The comparison with the cameral fixed Weil group

In addition, `s` is a section of the torsor `ρ` over the disc,
`a₀ : toralInvariants k R →ₐ[k] PowerSeries K` an arc of the invariant
quotient (with `[Algebra k K]`), and `u : Cameral.Evaluation Tw J.toGrp` an
evaluation of `J` on the cameral cover satisfying the root condition
`he : u.IsRoot`. The hypothesis
`hp : Cameral.FixedChart.param s chart = Spec.map (CommRingCat.ofHom a₀.toRingHom)`
says that in the frames `r` and `s` the disc point of the twisted base has
invariant coordinates `a₀`.

- `pointIso s a₀ hp he`: `untwistIso` followed by
  `Cameral.AffineChart.pointIso (.id ρ) s chart a₀.toRingHom hp he`, a natural
  isomorphism from `affinePointFunctor discGroup.toGrp` to
  `Cameral.parameterTest a₀.toRingHom ⋙ Cameral.rootFunctor k R`. Its target
  sends `L` to the root points `Cameral.rootPoints k R` over `L`, regarded as
  an algebra over the invariants through `a₀`.
- `rootComparison`: `pointIso` followed by the inclusion
  `Cameral.inclusion k R` of root points into fixed points.
- `comparison hg hp he`: for a root datum with free finite lattices that is
  reduced, and a base `b` in good characteristic (`hg : GoodCharacteristic k b`),
  the composite of `rootComparison`, `FixedWeil.baseIso` for the algebra
  structure given by `a₀`, and `Local.discCoverIso a₀ hg`. It is a morphism
  `affinePointFunctor discGroup.toGrp ⟶ FixedWeil.pointFunctor
  (Local.cameralAction (Local.extendArc a₀)) (Local.characterAction R)`, of the
  type of the map `g` in `IsCameralDiscMap (Local.extendArc a₀)`.
- `tangentComparison_comparison`: `comparison` satisfies
  `FixedWeil.TangentComparison`. Injectivity holds because `pointIso` is an
  isomorphism and the inclusion is injective. A dual point reducing to `1`
  satisfies the root condition by `Cameral.mem_rootPoints_dual`, so it lifts
  through `pointIso.inv`. The tangent criterion above and
  `FixedWeil.TangentComparison.comp_iso` for `Local.discCoverIso` finish the
  proof.
- `isIso_comparison`: if `a₀ (rootDiscriminant k R) ≠ 0`, the restriction of
  `comparison` to tests over `LaurentSeries K` is an isomorphism. The
  discriminant becomes a unit in Laurent series, so in every such test.
  There `Cameral.mem_rootPoints_of_unit` makes the inclusion of root points
  bijective; the other factors are isomorphisms.
