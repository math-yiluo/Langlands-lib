# Disc comparisons of the global fixed map at every point outside the regular open

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010),
§4.8 (pp. 67–68), constructs for a generically regular parameter `a` over an
algebraically closed field a homomorphism `J_a → J♭_a` that is an isomorphism
over the regular open `U` and that, on the completed disc at each point outside
`U`, is the local comparison with the normalized cameral torus (Corollaire 4.8.1).
In the Library the global map is `SplitComponent.fixedMap` of the glued
evaluation `AdaptedFrames.evaluation`, and the per-point disc condition is
`HasGenericDiscComparisons` (module `Langlands.Ngo.Hitchin.CameralDiscSquareGlobal`).
This module produces, at every point outside the regular open, the formal disc,
the arc and the local data that the disc theorems of that module take as
hypotheses. It thereby proves `HasGenericDiscComparisons` for the fixed map,
conditionally on two statements of the Library that are not proved here:
`SplitComponent.DiscNormalizationStatement` (module
`Langlands.Ngo.Hitchin.DiscNormalization`) and
`SplitComponent.ComponentPresentationStatement` (module
`Langlands.Ngo.Hitchin.ComponentPresentation`). The arguments are derived;
Ngô's text has no separate statement for them.

## Formal discs

Let `X` be a curve over a field `k`, `t : Spec K ⟶ Spec k` a point with values in a
field `K`, and `d : FormalDisc X t` a formal disc of the family over `t`.

- `FormalDisc.map_closedPoint d x hd`: if `d` is centred at `x : Over.mk t ⟶ X`
  (`hd : d.point = x.left`), the closed point of `Spec K⟦X⟧` goes under `d.map`
  to the marked point `mark X x` of the closed point of `Spec K`. The proof
  shows that `d.map` precomposed with the spectrum of the constant coefficient
  map is `mark X x`, by the two projections of the fibre product
  (`d.over` and `hd`). It then uses that the spectrum of this local homomorphism
  sends the closed point to the closed point.
- `FormalDisc.range_subset d V hV`: if the closed point of the disc lies in an
  open `V`, the whole image of `d.map` lies in `V`. Every point of `Spec K⟦X⟧`
  specializes to the closed point, and opens are stable under generization.
- `AdaptedFrames.exists_formalDisc Fr x hx`, for a smooth curve of relative
  dimension one (`[SmoothOfRelativeDimension 1 X.hom]`), an adapted family `Fr`
  of line frames for an open `rs` and a parameter `a`, and a point `x` whose
  marked closed point is outside `regularOpen X rs a`: some formal disc `d` is
  centred at `x` (`d.point = x.left`) and its image lies in one of the opens
  `Fr.W i`. The disc comes from `smoothCurveFormalDisc`. The open comes from the
  covering field `Fr.cover`, and the two lemmas above apply.

## The arc on a disc

The setting is that of `SplitComponent.isCameralDiscSquare_fixedMap` without
the disc data. There are a twisted toral dilation `E` of a toral twist `Tw` for
a root datum `R` with character lattice `M` and cocharacter lattice `N` (both
in the universe of the curve), a line bundle `D`, a parameter
`a : Parameter X (E.twistedBase D) (Over.mk t)` and an adapted family `Fr` of
line frames for the regular open `E.twistedRegular D`.

- `AdaptedFrames.discArc E D Fr d i hdi s hK`, for a formal disc `d` with image
  in `Fr.W i` (`hdi`), a torsor section `s` on the disc, a `k`-algebra
  structure on `K` and `hK : Spec.map (algebraMap k K) = t`: the arc
  `toralInvariants K R →ₐ[K] PowerSeries K` obtained by applying
  `Local.extendArc` to `DiscChart.arc` of the disc line frame
  `AdaptedFrames.discLineFrame E D d Fr i hdi` and `s`. It is the disc point
  of the twisted base read in these coordinates, as an invariant arc over the
  field of the disc.
- `AdaptedFrames.discMap_discArc E D Fr d i hdi s hK`: `DiscCover.discMap` of
  this arc followed by `Spec.map (ofHom (invariantScalarMap k K R))` is the
  split quotient coordinate
  `(E.baseCoords (AdaptedFrames.discLineFrame E D d Fr i hdi) s (DiscChart.base E D a d)).left ≫ pullback.fst _ _`
  of the disc point `DiscChart.base E D a d`. The proof combines
  `DiscChart.param_arc`, `DiscChart.param_chart` and `Local.extendArc_apply`.

## Generic disc comparisons of the fixed map

The further data are those of `SplitComponent.fixedMap`: a group dilation `h`
with centralizer group `J`, a torsor section `sP` on a cover `P`, and
`hs`, which says that `P` represents `ρ.F` via `sP`: for every `Z` over
`X.left`, pulling `sP` back along maps `Z ⟶ P` is a bijection onto the
sections of `ρ.F` on `Z`, so each section on `Z` is the pullback of `sP` along
exactly one map `Z ⟶ P`. Further data are a Weyl evaluation `u` with
`he : u.Regular`, the statements `hd : CameralDilationStatement` and
`ht : TwistedTorusChartStatement`, a Weyl datum `W`, a marked split cameral
component `Sc` for the deck sections `W.deckSections sP hs` and the action
`W.twistedAction E D`, a unit restriction `Er`, power coordinates `U` and `Q`,
and a `ℤ`-basis `bb` of the cocharacter lattice `N`.

- `SplitComponent.hasGenericDiscComparisons_fixedMap E D h sP u Fr he hd ht hs W
  Sc Er U bb Q hN hP hg hα ht₁ hV hr hev`: assume
  - `hN : DiscNormalizationStatement` and `hP : ComponentPresentationStatement`;
  - `K` algebraically closed, and the curve smooth of relative dimension one,
    proper and geometrically connected;
  - `M` and `N` free and finite over `ℤ`, the root datum reduced, and a base `b`
    with `hg : GoodCharacteristic k b`;
  - the twisted cover `(E.twistedCover D).left` finite and flat, `P.hom` finite
    and étale, the cover étale over the regular open, and the split cameral
    cover Noetherian;
  - `Sc.projection.left` and `Sc.ν ≫ (splitCameralCover X P (E.twistedCover D) a).hom`
    affine morphisms;
  - `hα`: the Weyl action is simply transitive over the regular open;
  - `ht₁`: the marked point of `Sc` lies over the regular open;
  - `hV`: the regular open of `a` is nonempty;
  - `hr : u.IsRoot`, and `hev` any proof that the glued evaluation respects deck
    translations.

  Then `HasGenericDiscComparisons E a (Sc.fixedMap act Er U bb Q hev)`, for
  the `k`-algebra structure on `K` given by `(Spec.preimage t).hom : k →+* K`.

  The proof takes a point `x` outside the regular open and the disc `d` in
  `Fr.W i` from `AdaptedFrames.exists_formalDisc`. It takes a torsor section `s`
  on the disc (`DiscCover.torsorFrame`, which uses that `K` is algebraically
  closed) and the map `f₀` from the disc to `P` with `ρ.F.map f₀.op sP = s`;
  this map exists by the surjective half of the bijection `hs` on the disc.
  The arc is `α := AdaptedFrames.discArc E D Fr d i hdi s hK`
  with `hK := DiscChart.spec_preimage_algebra`. Its discriminant is nonzero by
  `DeltaCodimension.DiscCover.discriminant_ne_zero`. The disc meets the regular
  open because the regular open is nonempty
  (`FormalDisc.extend_preimage_ne_bot`, `FormalDisc.extend_id`). The cameral
  algebra of `α` is then finite over `K⟦X⟧` by `Local.lieDefectIndex`, after
  `GoodCharacteristic` passes from `k` to `K`.
  `DeltaCodimension.DiscCover.framed_square_point` gives the point `y` of the
  twisted space over the cameral disc, with its cartesian square and Weyl
  relation. `hN` applied to `y` gives the normalization data `fN`, `hfN`,
  `hfρ`, `hn`, `hfst` and `hsnd`. The statement `hN` is phrased over the disc
  object `Over.mk ((d.map ≫ a.left) ≫ (E.twistedBase D).hom)`. That object has
  the same scheme as `Over.mk d.toCurve` and an equal structure map. The proof
  transports `f₀` and `y` along this identification. The Weyl relation follows
  from `SchemeAction.naturality`. `hP` at `d.map` gives the presentation `hc`
  of the pulled back marked component. Finally
  `SplitComponent.isCameralDiscMapOnGenericPoints_fixedMap` gives the
  normalized diagram on geometric generic points. `DiscChart.discMap_extendArc`
  with `DiscChart.param_arc` gives the coordinate condition, in the frames
  restricted along the identity of the field.

## Scope

The result is conditional on `DiscNormalizationStatement` and
`ComponentPresentationStatement`, which this module does not prove. Combined
with `cameralPicardDiscs_of_generic`, it gives `CameralPicardDiscs` for the
fixed map only under the generic point criterion
`CameralPicardDiscsOfGenericStatement` and the affine, smooth and invertibility
hypotheses of that theorem. Those are not proved here. The fixed-map theorem
sets `maxHeartbeats 4000000`.
