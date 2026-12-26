# The global fixed map: isomorphism over the regular open and disc comparisons

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010),
§4.8 (pp. 67–68), constructs for a generically regular parameter `a` over an
algebraically closed field a homomorphism `J_a → J♭_a` from the regular
centralizer to a smooth group scheme of finite type. It is an isomorphism over the
regular open `U`. On the completed disc at each point outside `U` it is the local
comparison with the normalized cameral torus (Corollaire 4.8.1).

In the Library the global map is `SplitComponent.fixedMap` (module
[`ComponentFixedMap`](ComponentFixedMap.md)) of the evaluation
`AdaptedFrames.evaluation` glued over an adapted family of line frames (module
[`TwistedTorusEvaluation`](TwistedTorusEvaluation.md)). The disc comparison
for a homomorphism `j` of commutative group schemes over the geometric curve is the
condition `CameralPicardDiscs E a j` (module
[`CameralPicardDefect`](CameralPicardDefect.md)). It says that both group
schemes are affine and smooth over the curve, that the base change of `j` to
the regular open is an isomorphism, and that at every point outside the regular
open some formal disc and arc carry the normalized local model of `j`, with the
arc read in a line frame and a torsor section on that disc. This module proves
the first two parts of that condition for the fixed map. It then assembles the
whole condition from the generic point criterion
`CameralPicardDiscsOfGenericStatement` (module
[`GenericDiscComparison`](GenericDiscComparison.md)) and the per-point result
`SplitComponent.hasGenericDiscComparisons_fixedMap` (module
[`CameralDiscExists`](CameralDiscExists.md)). The arguments are derived. Ngô
states the isomorphism over `U` and the disc comparison without a separate proof
for this construction.

## Setting

The setting is that of `SplitComponent.hasGenericDiscComparisons_fixedMap`.
There is a curve `X` over a field `k` with a point `t : Spec K ⟶ Spec k`.
`E` is a twisted toral dilation of a toral twist `Tw` for a root datum `R` with
character lattice `M` and cocharacter lattice `N`, both in the universe of the
curve. `D` is a line bundle, `J` a commutative group scheme over the base of the
twist, and `h` a group dilation of `J`. The data `sP`, `hs` give an étale torsor
section with its bijectivity, and `W` is a Weyl structure. `u` is a regular
evaluation (`he`), and `hd`, `ht` are the dilation and twisted torus chart
statements. `a` is a parameter and `Fr` an adapted family of line frames for the
regular open `E.twistedRegular D`. `Sc` is a split component of the normalized
split cameral cover, with marked point `t₁`, `r₁` and pair of subgroups `Lw`.
Finally `Er` is the unit restriction along the projection of `Sc` to a group
`J₁`, `U` and `Q` are power coordinates `J₁ → K₁ → V₁`, and `bb` is a basis of
`N`. The hypothesis `hev` says that the glued evaluation respects the deck
translations, and `Sc.fixedMap act Er U bb Q hev` is the map from the
centralizer `centralizer X (h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm
E.baseAction) D)) a` to the fixed group `Q.fixedGroup (Sc.fixedAction act Er U
bb)`.

## Results

- `SplitComponent.isChartMap_gluedFixedMap E D h sP u Fr he hd ht hs W Sc Er U
  bb Q hev`: the fixed map followed by `Q.fixedInclusion` is a chart map
  (`UnitRestriction.IsChartMap`) for the line twisted regular chart
  `cameralLineChart sP u he E h hd ht hs W D`. It is
  `SplitComponent.isChartMap_fixedMap` applied to
  `AdaptedFrames.evaluation_extends`, which says that the glued evaluation
  extends that chart.
- `SplitComponent.fixedMapRegularIso E D h sP u Fr he hd ht hs W Sc Er U bb Q
  hα ht₁ hev` (the entry definition): the isomorphism, over the regular open
  `regularOpen X (E.twistedRegular D) a`, from the base change of the
  centralizer to the base change of the fixed group. It is
  `SplitComponent.regularFixedIso` for the chart above, with the splitting
  `W.deckSections_isSplitting sP hs` and the chart map of the previous item.
  Its hypotheses are those of `SplitComponent.regularFixedIso`:
  - a smooth, proper, geometrically connected curve of relative dimension one;
  - a perfect field `K`;
  - a finite twisted cover, étale over the regular open, and a finite étale `P`;
  - a Noetherian split cameral cover;
  - `hα`: the Weyl action on the twisted cover is simply transitive over the
    regular open;
  - `ht₁`: the marked point lies over the regular open.
- `SplitComponent.fixedMapRegularIso_hom`: the forward map of this isomorphism
  is the base change of the fixed map along the inclusion of the regular open
  (by definition).
- `SplitComponent.isIso_regular_fixedMap`: under the same hypotheses, that
  base change of the fixed map is an isomorphism, by
  `SplitComponent.isIso_regular_of_chartMap`.
- `SplitComponent.cameralPicardDiscs_fixedMap E D h sP u Fr he hd ht hs W Sc Er
  U bb Q hG hN hP hg hα ht₁ hV hr hev hJ hJ₁ hn`:
  `CameralPicardDiscs E a (Sc.fixedMap act Er U bb Q hev)`. It is proved by
  `cameralPicardDiscs_of_generic` (module
  [`CameralDiscSquareGlobal`](CameralDiscSquareGlobal.md)), whose inputs come
  from these sources:
  - affineness and smoothness of the centralizer come from
    `isSmoothAffineGroup_centralizer` and
    `GroupDilation.isSmoothAffineGroup_commGroup` (module
    [`SmoothAffineGroup`](SmoothAffineGroup.md)), given `hJ`;
  - affineness and smoothness of the fixed group come from
    `PowerCoordinates.isSmoothAffineGroup_fixedGroup`, given `hJ₁` and `hn`;
  - the isomorphism over the regular open is `isIso_regular_fixedMap`, which
    uses that an algebraically closed field is perfect;
  - the per-point disc data come from
    `SplitComponent.hasGenericDiscComparisons_fixedMap`.

  The hypotheses are:
  - `hG : CameralPicardDiscsOfGenericStatement`;
  - `hN : SplitComponent.DiscNormalizationStatement`;
  - `hP : SplitComponent.ComponentPresentationStatement`;
  - `hJ : IsSmoothAffineGroup J`: the group `J` on the base of the twist is
    affine and smooth;
  - `hJ₁ : IsSmoothAffineGroup J₁`;
  - `hn`: the order of `Lw.2` is a unit in the global sections of the
    geometric curve;
  - the instance and data hypotheses of
    `SplitComponent.hasGenericDiscComparisons_fixedMap`. These are an
    algebraically closed `K` and a smooth proper geometrically connected curve
    of relative dimension one. The lattices `M`, `N` are free and finite, the
    root datum `R` is reduced, and `hg : GoodCharacteristic k b`. The twisted
    cover is finite and flat and étale over the regular open, and `P` is finite
    and étale. The split cameral cover is Noetherian, and the two projections
    of `Sc` are affine. The remaining data are `hα`, `ht₁`, a nonempty regular
    open (`hV`), `hr : u.IsRoot` and `hev`.

## Status

`SplitComponent.cameralPicardDiscs_fixedMap` is conditional on three statements
of the Library that this module does not prove:
`CameralPicardDiscsOfGenericStatement`,
`SplitComponent.DiscNormalizationStatement` and
`SplitComponent.ComponentPresentationStatement`. It also takes as hypotheses the
smoothness and affineness of `J` and `J₁` and the invertibility of the order of
`Lw.2`. The isomorphism over the regular open (`fixedMapRegularIso`,
`isIso_regular_fixedMap`) is not conditional on these statements.
