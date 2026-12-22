# Evaluation of the line twisted group in all frames

This module constructs the evaluation data used for the homomorphism
$J_a \to J^\flat_a$ of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), §4.8, Corollary 4.8.1, p. 68, for the centralizer
twisted by a line bundle `D`. The construction is derived: Ngô obtains the map
from the normalization of the cameral curve, while here a section of the
twisted centralizer is evaluated on the cameral cover in every frame, including
frames over the non-regular locus, and the local evaluations are glued.

The result `AdaptedFrames.evaluation` is a `TorusEvaluation` (module
`TorusEvaluation`) of the line twisted group
`h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)` along a
parameter `a : Parameter X (E.twistedBase D) A`, for the twisted cover
`E.twistedCover D`. It agrees with the line twisted regular chart
`cameralLineChart s u he E h hd ht hs W D` on regular frames
(`evaluation_extends`) and respects the deck translations
(`evaluation_respectsDeck`), so it is an input of `SplitComponent.fixedMap`
(module `ComponentFixedMap`).

Throughout, `u : Cameral.Evaluation Tw J.toGrp` evaluates the group `J` on the
cameral cover of the toral twist `Tw` in every cameral frame, and
`h : GroupDilation J.toGrp (.ofGm E.baseAction) σ` is a dilation of `J` along
the base action of the dilation `E`. The hypotheses `he : u.Regular`,
`hd : CameralDilationStatement`, `ht : TwistedTorusChartStatement`, the
bijectivity `hs` of the section `s` and `W : Tw.Weyl` are those of
`cameralLineChart`. The module takes `hd` and `ht` as hypotheses and does not
prove them.

## Evaluation in a line frame

- `RegularTorusFrame.untwistTop E D F e` reads a frame `F` of the twisted cover
  over the whole base `⊤` in a line frame `e` of `D`. The result is a frame of
  the untwisted cover `Tw.cover` over the chart of the base, with no regularity
  condition. `RegularTorusFrame.cameralTop s F` is the cameral frame
  determined by the outer frame (through `s`) and the toral lift.
  `widen_untwistTop_cameralTop` states that on regular frames this is the
  cameral frame of `RegularTorusFrame.untwist` (by definition).
- `framedTop s E D u h F e` sends a point `g` of the line twisted group to the
  evaluation by `u`, in the cameral frame of `F.untwistTop E D e`, of the
  coordinate `h.coord` of `g` in the line frame `e`.
- `framedTop_widen`: for a regular frame `F`, `framedTop` of `F.widen` is the
  chart `(cameralLineChart s u he E h hd ht hs W D).ev F` in every line frame.
  This is the first part of `cameralLineChart_spec`.
- `framedTop_restrict`: the evaluation is natural under restriction of the
  test, with the frame and the line frame restricted. The auxiliary results
  are `RegularTorusFrame.ext_fields`, `cameralTop_lift`, `cameralTop_restrict`,
  `chart_basePoint_restrict`, `untwistHom`, `untwistTop_restrict`,
  `coord_restrict` and `framedTop_restrict_apply`.
- `framedTop_move`: moving the frame by `q` (`RegularTorusFrame.move` with the
  deck sections `W.deckSections s hs` and the action `W.twistedAction E D`)
  changes the evaluated character `χ` to `(weylLift act q).weightEquiv χ`.
  The auxiliary results are `cameralTop_move` and `untwistTop_move`.
- `RegularTorusFrame.narrow` regards a frame over `⊤` whose base lies in the
  regular open as a regular frame. `RegularTorusFrame.restrict_restrict`
  composes restrictions and `RegularTorusFrame.move_restrict` states that
  restriction commutes with `RegularTorusFrame.move` for the twisted action.
- `framedTop_congr` rewrites the three arguments of `framedTop`.
  `framedTop_indep`: over the regular open, `framedTop` does not depend on the
  line frame, since both sides are the regular chart by `framedTop_widen`.
  `framedTop_congr_regular` combines the two.

The module does not show that `framedTop` is independent of the line frame
off the regular open. The adapted families below are chosen so that the gluing
only compares line frames over the regular open.

## Descent along open immersions

- `openSieve_isSheafFor`: let `S` be a sieve on a test `Wt` over a scheme `Y`
  such that every point of `Wt` lies in the image of an open immersion in `S`.
  Then every representable presheaf satisfies the sheaf condition for `S`.
  The proof uses the subcanonical fppf topology over `Y` and the Zariski
  covering given by the open immersions. `openSieve_hom_ext` and
  `openSieve_existsUnique` are the separation and gluing statements.
- `units_existsUnique` and `units_ext` are the same statements for
  homomorphisms from `Multiplicative M` to the units of global sections. They
  go through the identification `RelativeMultiplicativeType.pointsEquiv` of
  such homomorphisms with points of `diagonalizable Y M`. `units_map_comp`
  composes the restriction maps on units.

## Adapted line frames

- `rangeFrame D y hZ` is the line frame on a test whose image lies in the open
  `D.trivializingOpen y`, restricted from `localFrame D y`.
- `AdaptedFrames rs a D` consists of opens `W i` of the curve
  `(family X A).left`, indexed by a type `index`, with a line frame of `D` on
  each `W i`, such that every point outside `regularOpen X rs a` lies in some
  `W i` (`cover`) and two different opens meet only inside the regular open
  (`disjoint`).
- `AdaptedFrames.Admissible U`: either the image of `U` lies in the regular
  open and `D` has a line frame on `U`, or the image of `U` lies in some `W i`.
  `admissible_of_hom` shows stability under maps of tests, which gives the
  sieve `AdaptedFrames.sieve V`. `sieve_covers` shows that every point of a
  test has an admissible open neighbourhood: a trivializing open of `D`
  intersected with the regular open at a regular point, and some `W i`
  otherwise.
- `AdaptedFrames.chosen hU` is the prescribed line frame on an admissible test:
  the restriction (`frameAt`, `toOpen`) of the frame of a chosen `W i`
  containing the image, and otherwise some line frame. `hom_ext_ι`,
  `frameAt_congr` and `frameAt_restrict` are the auxiliary results.
- `chosen_restrict`: for a map `q : U' ⟶ U` of admissible tests, either the
  image of `U'` lies in the regular open, or the prescribed frame on `U'` is
  the restriction of the prescribed frame on `U`. A non-regular point of `U'`
  lies in only one of the opens, by `disjoint`.

## The global evaluation

- `range_subset_regular` passes the regularity of a test over the curve to
  its image under the parameter. `parameterOver a U` is the identity of a test
  `U` from its structure through `a` to its structure over `X`, and
  `parameterOver_naturality` is its naturality. `charMove q` is the
  automorphism of `Multiplicative M` given by `(weylLift act q).weightEquiv`.
- `AdaptedFrames.localHom F g p hp`: on an admissible test `p : U ⟶ V`, the
  value of `framedTop` on the restricted frame, the prescribed line frame read
  through `parameterOver a U`, and the point of the twisted group given by
  `p ≫ g` (through `GroupScheme.baseChangePointsEquiv`). `localHom_one`,
  `localHom_mul` and `localHom_comp` are its algebraic and functorial
  properties.
- `localHom_restrict`: the local values are compatible with restriction. On a
  test over the regular open this is `framedTop_indep`; otherwise it is
  `chosen_restrict` together with `framedTop_restrict`.
- `globalHom` is the unique gluing of the local values given by
  `units_existsUnique`, and `globalHom_spec` states that it restricts to each
  local value.
- `AdaptedFrames.evaluation` is the resulting
  `TorusEvaluation X (E.twistedCover D) P (h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)) M a`;
  `evaluation_ev` unfolds its value to `globalHom`.
- `evaluation_extends`: `evaluation` extends `cameralLineChart s u he E h hd ht hs W D`,
  by `framedTop_widen` and the naturality of the chart.
- `evaluation_respectsDeck`: `evaluation` satisfies
  `RespectsDeck act (W.deckSections s hs) (W.twistedAction E D) (W.twistedAction_invariant E D)`,
  by `move_restrict` and `framedTop_move`.

The module does not construct an adapted family; it takes one as data.
