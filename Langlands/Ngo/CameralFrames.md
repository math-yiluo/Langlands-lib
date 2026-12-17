# The torsor of frames and cameral lifts over a regular parameter

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.3.3 (p. 11) and §1.4 (p. 13, (1.4.2),
§1.4.4), builds the cameral cover and the regular centralizer by twisting split objects. Over
a parameter `c : B → A.base.bundle` landing in the regular open, a point of the twisted cameral
cover over `c` (a *lift*) and a frame of the outer torsor `ρ` together give a split model of
the situation. This module shows that such pairs form an étale torsor under the semidirect
product `P.weylGroup ⋊[weylAction a] D`. It uses the notation of
[`CameralTorus`](CameralTorus.md): `LiftOver c T` is the set of lifts of the parameter over a
test `T` over `B`, `restrictLift` restricts them, and `Weyl.moveLift s x q` moves a lift `x` by
the inverse of the Weyl part of `q`, read in the frame `s`.

## Locally constant labels

`Weyl.twistLabel a h w` is the pointwise action `t ↦ weylAction a (h t) (w t)` of a locally
constant `D`-label on a locally constant Weyl element. `Weyl.chart_act_sectionOf` is the change
of frame by a locally constant label `h`. In the frame `ρ.act s h`, the section
`ConstantFinite.sectionOf w` of the constant Weyl group (from
[`ConstantFiniteSections`](../GroupScheme/ConstantFiniteSections.md)) has the same image as
`sectionOf (twistLabel a h w)` in the frame `s`. On each piece where `h` and `w` are constant,
this is the `changeFrame` axiom of the twisted Weyl group `W`. The two sides agree because they
agree on each such piece (`ConstantFinite.hom_ext_of_const`).

## The sheaf of pairs

- `liftPresheaf c` is the presheaf `T ↦ LiftOver c T` on tests over `B`. The scheme
  `liftScheme c`, the fibre product of `c.left` and the cameral cover `A.cover.left` over
  `B`, represents it (`liftEquiv`, `liftEquiv_naturality`). The étale topology is
  subcanonical, so `liftPresheaf_isSheaf` follows.
- `pairPresheaf c` is the product of the pulled-back torsor `ρ.pullback r` with the lifts
  (a universe lift of the product presheaf). `pairPresheaf_isSheaf` holds because products
  of sheaves are sheaves. `mkPair s x`, `pairFrame` and `pairLift` build and project pairs.
  `pairPresheaf_map` says that restriction acts by restricting the frame and the lift.

## The action

For a locally constant `g` with values in the semidirect product, `pairAct W e g` moves the
frame of `e` by the `D`-part of `g` and the lift by the action of
`W.chart (pairFrame e) (sectionOf (g.map fun q => q.left⁻¹))`. In other words, the lift moves
by the inverse of the Weyl part of `g`, read in the original frame.

- `pairAct_const`: for a constant label `q` this is
  `mkPair (ρ.act s (const q.right)) (W.moveLift s x q)`, the translation prescribed in
  `CameralTorus`.
- `pairAct_one`, `pairAct_restrict`: the unit acts trivially and the action commutes with
  restriction.
- `pairAct_mul`: the action is a right action. The frame part follows from the
  torsor axiom of `ρ`. For the lift, `Weyl.chart_act_sectionOf` moves the second Weyl label
  into the original frame, where it becomes
  `weylAction (g t).right ((g' t).left)⁻¹`. Multiplicativity of `sectionOf`
  (`ConstantFinite.sectionOf_mul`) and the multiplication rule of the semidirect product
  then give the label of `g * g'`.
- `pairAct_existsUnique`: assume `W.SimplyTransitive` (the content of
  `ToralTwistTorsorStatement`) and that `c` lands in the regular open. Then two pairs differ
  by a unique `g`. The `D`-part comes from simple transitivity of `ρ`. The Weyl part is the
  locally constant labelling (`ConstantFinite.labels`) of the unique section of the twisted
  Weyl group that takes one lift to the other (`Weyl.division`), read back through the chart
  of the frame and inverted. Uniqueness uses injectivity of `sectionOf` and of the chart.
`pairTorsor W c hW hc hl` collects these facts into an `EtaleRightTorsor` over `B` for
`P.weylGroup ⋊[weylAction a] D`. For local nonemptiness it takes as hypothesis `hl` an
étale cover of `B` on whose members a frame and a lift both exist. Each such frame and lift
form a pair. Under good characteristic, `ToralTwist.locally_frame_lift` (in
[`CameralLocalLifts`](CameralLocalLifts.md)) provides such a cover.
