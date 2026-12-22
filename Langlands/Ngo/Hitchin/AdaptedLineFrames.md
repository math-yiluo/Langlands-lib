# Adapted line frames on a curve

The module `TwistedTorusEvaluation` evaluates the centralizer twisted by a line
bundle `D` in every frame of the twisted cameral cover, given an adapted family
of line frames (`AdaptedFrames rs a D`): opens `W i` of the family curve that
cover the non-regular points of the parameter `a`, each with a line frame of
`D`, such that two distinct opens of the family meet only in the regular open.
This module constructs such a family on the geometric curve, which is where
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §4.8, Corollary 4.8.1, p. 68, compares the regular centralizer with the
normalized fixed torus. The construction is derived: Ngô works with the
normalization of the cameral curve and needs no frames; here the frames are an
input of the evaluation, and their existence uses that the non-regular locus
of a generically regular parameter on a curve is a finite set of closed points.

## Isolated non-regular points

- `AdaptedFrames.ofIsolated D h` is an adapted family when every non-regular
  point `y` has an open neighbourhood `O` containing no other non-regular
  point (hypothesis `h`). The index is the set of non-regular points; for such
  a point `y`, the open `W y` is the chosen neighbourhood intersected with the
  preimage of the trivializing open `D.trivializingOpen` of the image of `y`
  in `X`, and its frame is the restriction of the local frame of `D` there
  (`rangeFrame`). Every non-regular point `y` lies in its own `W y`, and a
  non-regular point in `W y ∩ W y'` equals both `y` and `y'`.

## On the geometric curve

Here `X : Over (Spec k)` is smooth of relative dimension one, quasi-compact and
geometrically connected, `t : Spec Ω ⟶ Spec k` is a morphism from the
spectrum of a field `Ω` (for instance a geometric point), and
`a : Parameter X C (Over.mk t)` is a parameter over the base change
`family X (Over.mk t)` of `X` to `Ω`. No hypothesis on `Ω` is needed.

- `AdaptedFrames.isolated_of_curve X t rs a hne`: if the regular open of `a` is
  nonempty (`hne`), every non-regular point has an open neighbourhood with no
  other non-regular point. The geometric curve is integral (a smooth
  geometrically connected curve is geometrically integral), noetherian and of
  Krull dimension at most one, so the complement of the nonempty regular open
  is a finite set of closed points; the complement of the other non-regular
  points is the required neighbourhood.
- `AdaptedFrames.nonempty_of_curve X t rs a D hne`: under the same hypotheses,
  `Nonempty (AdaptedFrames rs a D)`, by `ofIsolated` and `isolated_of_curve`.

## Points of the regular base

- `FramedFibre.regularOpen_special_nonempty rs a b`: for a smooth `X` and a
  point `b : Spec Ω ⟶ (regularBase X rs a).left` of the base over which the
  parameter is generically regular, the specialized parameter
  `FramedFibre.special rs a b` has a nonempty regular open. This is the
  hypothesis `hne` of `nonempty_of_curve` for such parameters. It follows from
  `genericallyRegular_regularParameter` and the stability of generic
  regularity under pullback (`genericallyRegular_pullback`).
