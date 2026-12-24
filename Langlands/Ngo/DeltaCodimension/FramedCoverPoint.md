# The framed point of the split cameral cover of a disc

Module `Langlands.Ngo.DeltaCodimension.FramedCoverPoint`.

`DiscCover.framed_square` (module `Langlands.Ngo.DeltaCodimension.FramedCover`)
proves `IsCameralDisc σ (E.twistedCover D) F q.left a` for a point `q` of the twisted
base over a formal disc `d`, framed by a line frame `r` and a torsor section `t`,
whose coordinates are the arc `a` (hypothesis `ha`). Its proof builds a point `y` of
the twisted space over the split cover `discProjection a` of the disc and keeps only
its pullback and equivariance properties. This module records `y` together with the
equation that defines it: in the frame `(r, t)`, `y` reads as the tautological point
`splitLift k a` of the split toral space. This is the form needed when the point `y`
itself, and not only the cameral disc it produces, is compared with other
constructions on the same disc.

## Contents

- `isPullback_of_charts`: a square `y, i, π, q` in `Over X` is a pullback once
  injective charts `t`, `c` natural in the test object carry it to a pullback square
  of schemes (with `c (x ≫ π) = t x ≫ π'`). The same argument appears as a private
  lemma in `FramedCover`; it is restated here so that it can be used outside that file.
- `exists_spacePoint`: a morphism `l` to the split toral space over the framed point
  `basePoint E e s (𝟙 S) q` of the base (the equation `hl`) is `spacePoint E e s i y`
  for some point `y` of the twisted space. Also a public restatement of a private
  lemma of `FramedCover`; the proof constructs `y` by the inverse of the space
  coordinates `E.spaceCoords`.
- `IsFramedDiscPoint E r t q a σ F j y` (a `Prop`): the conjunction of
  1. `spacePoint E r t i y = splitLift k a`, where `i` is `discProjection a` seen as a
     morphism over `X`;
  2. `IsPullback y.left (discProjection a) (E.twistedCover D).left q.left`;
  3. for every Weyl group element `w`, the automorphism `Spec (Local.cameralAction a w⁻¹)`
     of the split cover moves `y` as `σ` acts by the deck section `F.coord w`
     restricted along `i ≫ j`.
- `exists_isFramedDiscPoint`: under the hypotheses of `framed_square`, with the same
  explicit arguments in the same order (`E H σ hσ d r t q a ha s₀ F hf j hj`), a point
  `y` with `IsFramedDiscPoint E r t q a σ F j y` exists.
- `framed_square_point`: the same statement with the three properties written out.

## Proof

The proof of `exists_isFramedDiscPoint` is the proof of `framed_square` with the
point kept. The split square `split_square k a` and `ha` identify `splitLift k a` as a
point over `basePoint E r t (𝟙 _) q`, so `exists_spacePoint` gives `y` with property 1.
Property 2 follows from `isPullback_of_charts` applied to the charts `spacePoint` and
`basePoint`, which are injective (`spacePoint_injective`, `basePoint_injective`),
natural (`spacePoint_natural`, `basePoint_natural`) and compatible with the cover
(`basePoint_cover`). Property 3 is checked after `spacePoint E r t i`, which is
injective: naturality, `hf`, `hj`, `spacePoint_act` and `split_equivariant k a w`
reduce it to property 1.
