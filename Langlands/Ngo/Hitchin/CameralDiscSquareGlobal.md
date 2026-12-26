# The integral cameral square of the global fixed map on a formal disc

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §4.8, pp. 67–68, compares the regular centralizer `J_a` of a Hitchin
parameter `a` with its finite type Néron model `J♭_a`. This model is the
Weyl-fixed part of the torus induced from the normalized cameral curve, and the
comparison is a homomorphism `J_a → J♭_a` that is an isomorphism over the
regular open `U`. On each formal disc it restricts to the local comparison of
the centralizer with the normalized cameral torus.

In the Library the global map is `SplitComponent.fixedMap` (module
`Langlands.Ngo.Hitchin.ComponentFixedMap`) of a torus evaluation. The
evaluation used on the twisted Hitchin base is the glued evaluation
`AdaptedFrames.evaluation` (module `Langlands.Ngo.Hitchin.TwistedTorusEvaluation`).
The local comparison on a formal disc is `DiscChart.comparison`
(module `Langlands.Ngo.Hitchin.CameralDiscChart`) followed by pullback to the
normalized cameral cover. The base change of `J♭_a` to the disc is identified
with the fixed Weil group of the normalized cameral algebra by
`SplitComponent.discFixedPointIso` (module `Langlands.Ngo.Hitchin.CameralDiscFixed`).
This module proves that these maps form the integral square
`IsCameralDiscSquare` (module `Langlands.Ngo.Hitchin.CameralDiscSquare`). It
derives the normalized diagram on geometric generic points
`IsCameralDiscMapOnGenericPoints` (module
`Langlands.Ngo.Hitchin.GenericDiscComparison`), and names the per-point disc
input of the generic point criterion `CameralPicardDiscsOfGenericStatement`.

## From a square to the generic points

- `isCameralDiscMapOnGenericPoints_of_square α f g d ht hsq`: for an arc
  `α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω` with finite cameral algebra, a
  homomorphism `f : G ⟶ H` of commutative group schemes over the disc, a
  comparison `g` of the points of `G` with the fixed Weil group of the cameral
  algebra satisfying `FixedWeil.TangentComparison` (`ht`), and an identification
  `d` of the points of `H` with the fixed Weil group of the normalized cameral
  algebra, the square `IsCameralDiscSquare α f g d` (`hsq`) gives
  `IsCameralDiscMapOnGenericPoints α f`. The proof uses the square to show that
  `normalizedComparison g d` is the action of `f` on affine points, as in
  `groupHom_eq_of_square`, and evaluates this at the algebraic closure of the
  Laurent series field.

## The square of the global fixed map

The setting is that of `AdaptedFrames.coverValue_disc` (module
`Langlands.Ngo.Hitchin.CameralDiscAgree`). There is a twisted toral dilation `E`,
a line bundle `D` and a group dilation `h` with its centralizer `J₀`. There is a
parameter `a` over a field `K`, a formal disc `d`, a lift `f₀` of the disc to
the splitting cover `P` with section `s = ρ.F.map f₀.op sP` (`hsf`), a Weyl
evaluation `u` and an adapted family `Fr` of line frames. The data `he`, `hd`,
`ht`, `hs` and `W` define `Fr.evaluation sP E D u h he hd ht hs W`. To this
the module adds a marked split cameral component `Sc` for the deck sections
`W.deckSections sP hs` and the action `W.twistedAction E D`, a unit restriction
`Er`, power coordinates `U` and `Q`, and a basis `bb` of the cocharacter
lattice `N` over `ℤ`, as in `SplitComponent.fixedMap`. The fixed-map
construction uses the full cocharacter lattice `N` in the same universe as the
character lattice `M`.

Both disc theorems below also assume that the character and cocharacter
lattices `M` and `N` are free and finite over `ℤ`, that the root datum is
reduced (`[R.IsReduced]`), a base `b` with `hg : GoodCharacteristic k b`, a
`k`-algebra structure `[Algebra k K]` on the field of the disc, and that the
two projections `Sc.projection.left` and
`Sc.ν ≫ (splitCameralCover X P (E.twistedCover D) a).hom` are affine
morphisms (`IsAffineHom`).

- `SplitComponent.isCameralDiscSquare_fixedMap E D h d sP f₀ s hsf u Fr he hd ht hs W
  Sc Er U bb Q hg a₀ fN hfN hfρ hc hn i hdi hp hr y hy hfst hsnd hev`: in this
  setting, take an arc `a₀ : toralInvariants k R →ₐ[k] PowerSeries K` with
  finite cameral algebra of `Local.extendArc a₀`. Take a map `fN` from the
  spectrum of the normalized cameral algebra to the normalization `Sc.Z` over
  the disc (`hfN`) that is Weyl equivariant (`hfρ`). Assume induced
  presentations of the pulled back normalization from the pulled back marked
  component (`hc`) and from `fN` (`hn`). Take an open `Fr.W i` containing the
  disc (`hdi`), with `s` putting the disc point of the base at `a₀` in the disc
  line frame (`hp`), and the root condition `hr`. Take a point `y` of the
  twisted space over the cameral disc that is the tautological point
  `splitLift` in the disc line frame (`hy`), with the two normalization
  relations `hfst` and `hsnd` for `fN`. Finally let `hev` be any proof that the
  glued evaluation respects deck translations (for example
  `AdaptedFrames.evaluation_respectsDeck`). Then
  `IsCameralDiscSquare (Local.extendArc a₀)
   ((CommGroupScheme.baseChange d.map).map (Sc.fixedMap act Er U bb Q hev))
   (DiscChart.comparison E D h a d (AdaptedFrames.discLineFrame E D d Fr i hdi) s a₀ hg hp hr)
   (SplitComponent.discFixedPointIso Sc d.map Er U bb Q (Local.extendArc a₀) fN hfN hfρ hc hn)`.

  The proof compares the two sides at an algebra test `L` of the disc, a point
  `x` of the base changed centralizer and a character `m`. Write `x₀` for `x`
  read as a point of the centralizer over the curve, and `x'` for its image in
  the base changed fixed group. By the naturality of `baseChangePointsEquiv`
  (`Adjunction.homEquiv_naturality_right_symm`) and
  `SplitComponent.fixedMap_inclusion`, `x'` followed by the inclusion of the
  fixed group is `x₀` followed by the evaluation map. This is the hypothesis of
  `SplitComponent.coverPoint_restrict`, which says that the cover character
  `TorusEvaluation.coverPoint` of `x₀` restricts on the marked component to the
  character of `x'`. `SplitComponent.discFixedPointIso_hom_app` then writes the
  value of `discFixedPointIso` at `x'` as the restriction along `fN` of that
  cover character, and `AdaptedFrames.coverValue_disc` identifies this with
  the normalization map applied to the value of `DiscChart.comparison` at `x`.
  That value is the value of `normalizedCoverMap` (by definition).

- `SplitComponent.isCameralDiscMapOnGenericPoints_fixedMap` (same arguments):
  `IsCameralDiscMapOnGenericPoints (Local.extendArc a₀)
   ((CommGroupScheme.baseChange d.map).map (Sc.fixedMap act Er U bb Q hev))`.
  It follows from `isCameralDiscMapOnGenericPoints_of_square` and
  `DiscChart.tangentComparison_comparison`.

In the intended use, `fN`, `hfN`, `hfρ`, `hn`, `hfst` and `hsnd` come from
`SplitComponent.DiscNormalizationStatement`, `hc` from
`SplitComponent.ComponentPresentationStatement`, `y` and `hy` from
`DeltaCodimension.DiscCover.framed_square_point`, and `a₀` with `hp` from
`DiscChart.arc` and `DiscChart.param_arc`. This module takes them as
hypotheses.

## The per-point disc input

Fix a geometric point `t : Spec Ω ⟶ Spec k` of the base field, a twisted toral
dilation `E`, a line bundle `D` and a parameter
`a : Parameter X (E.twistedBase D) (Over.mk t)`.

- `HasGenericDiscComparisons E a j`, for `j : J ⟶ H` of commutative group
  schemes on the geometric curve: for every point `x` of the curve whose
  closed point is outside the regular open `regularOpen X (E.twistedRegular D) a`,
  there are an arc `α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω` and a formal
  disc `d` at `x` (`d.point = x.left`) with
  `IsCameralDiscMapOnGenericPoints α ((CommGroupScheme.baseChange d.map).map j)`.
  For this `α` there are also a line frame `r` and a section `s` on the same
  disc in whose coordinates the disc point of the base is
  `DiscCover.discMap α` followed by
  `Spec.map (ofHom (invariantScalarMap k Ω P))`. The last condition is the one
  in `CameralPicardDiscs` (module `Langlands.Ngo.Hitchin.CameralPicardDefect`),
  and the whole condition is the hypothesis on the points outside the regular
  open in `CameralPicardDiscsOfGenericStatement`. The map
  `(Spec.preimage t).hom : k →+* Ω` equips `Ω` with its `k`-algebra structure,
  as in `CameralPicardDiscs`.

- `cameralPicardDiscs_of_generic E hG β hβ a j hV hJa hHa hJs hHs hj hd`: given
  the generic point criterion `hG : CameralPicardDiscsOfGenericStatement`, the
  remaining hypotheses of that statement, and `hd : HasGenericDiscComparisons E a j`,
  the map `j` satisfies `CameralPicardDiscs E a j`. Those hypotheses are an
  algebraically closed `Ω`, a smooth geometrically connected curve of
  relative dimension one, a reduced root datum on free finite lattices with a
  base `β` of good characteristic (`hβ`), a nonempty regular open (`hV`),
  affine and smooth `J` and `H` (`hJa`, `hHa`, `hJs`, `hHs`), and `j`
  invertible over the regular open (`hj`). The proof applies `hG`.

## Scope

This module does not produce the disc, the arc or the data `fN`, `y`, `hc`
for a given point outside the regular open. It also does not prove
`CameralPicardDiscsOfGenericStatement`. The file sets `maxHeartbeats 4000000`.
