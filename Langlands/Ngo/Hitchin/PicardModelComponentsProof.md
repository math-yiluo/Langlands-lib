# Proof: Picard components of two generically isomorphic models on a curve

`Langlands.Ngo.Hitchin.picardModelComponents` proves
`PicardModelComponentsStatement`. Let \(X\) be a smooth proper geometrically
connected curve over an algebraically closed field \(k\). Let \(i:J\to K\) be
a homomorphism of smooth affine commutative group schemes on \(X\) with
geometrically connected fibres. Suppose \(i\) is an isomorphism over a
nonempty open \(V\). Then `picardComponentsMap X i` is bijective. The proof
uses no hypotheses beyond those of the statement.

The argument compares torsors through frames along a finite mark, that is,
trivializations of the torsor on a finite closed subscheme \(Z\) of \(X\).
It does not follow the proof of Ngô's Proposition 4.10.3. It proceeds in
three steps.

## 1. A finite congruence mark

`CongruenceLift.curve_mark` gives a closed immersion \(z:Z\to X\) with \(Z\)
finite, flat and of finite presentation over \(k\). It has the unique
congruence lifting property for \(i\). Let \(T\) be flat over
\(X\), let \(y\) be a point of \(K\) over \(T\), and suppose \(y\) agrees
along \(Z\) with the image of a point of \(J\). Then \(y\) lifts uniquely to
a point of \(J\). The mark is built chart by chart from principal opens
inside \(V\), by clearing denominators in coordinates
(`CongruenceLift.lift`, `CongruenceLift.exists_mark`).

## 2. A criterion through framed families

`MarkedReduction.bijective_of_covers` proves bijectivity on Picard
components for a finite mark satisfying two conditions,
`MarkedReduction.CoverLifts` and `MarkedReduction.AdaptedDetermines`.

* `CoverLifts`: over any parameter scheme, every family of \(K\)-torsors
  with a frame along \(Z\) has a reduction to \(J\). The reduction carries
  sections over an fppf cover whose images extend the frame.
* `AdaptedDetermines`: two reductions of one \(K\)-torsor on \(X\) are
  isomorphic if one carries such sections extending a frame \(m\) and the
  other carries a frame with image \(m\).

To prove the criterion, take a family \(Q\) of \(K\)-torsors over a
connected parameter scheme \(S\). The scheme \(D\) of frames of \(Q\)
along \(Z\) maps smoothly and surjectively to \(S\) (`FiniteMarks.cover`).
This map is open and has geometrically connected fibres, so \(D\) is
connected. Applying `CoverLifts` to the universal frame gives a reduction
of the pullback of \(Q\) over \(D\).

Every rational reduction admits a frame, since the scheme of frames along
the finite mark is smooth and surjective over the algebraically closed field.
Its image is a point of the frame cover, and `AdaptedDetermines` identifies
the rational reduction with the fibre of the family there. So the family
meets every rational reduction. `ConnectedReductions.bijective` then gives
bijectivity, by induction along the relation that defines Picard components.

## 3. The two conditions

Both conditions come from the unique congruence lifting of step 1 in the
module `Langlands.Ngo.Hitchin.PicardModel.FrameLifts`.

* `CongruenceLift.coverLifts` proves `CoverLifts`. Extend the frame of the
  \(K\)-torsor \(Q\) to sections \(q\) over an fppf cover \(U\), by
  smoothness. The transition function of \(q\) on \(U\times U\) is trivial
  along the mark, so it lifts uniquely to a \(J\)-valued cocycle.
  `CocycleFppfDescent.exists_torsor` glues this cocycle to a \(J\)-torsor
  \(P\) with a section \(u\) over \(U\). The map \(P\to Q\) is descended
  from \(P\times U\), and it carries \(u\) to \(q\). Lifting is preserved by
  the flat base change to a family of curves (`Lifting.pullback`).
* `CongruenceLift.adaptedDetermines` proves `AdaptedDetermines`. Extend the
  frame of the second reduction to sections over another cover. On the
  common refinement the two sections have images in \(Q\) that differ by a
  point of \(K\) trivial along the mark. The unique lift of this difference
  corrects one section so that the images agree, and `iso_of_local` gives
  the isomorphism (`iso_of_adapted`).

The supporting modules are in `Langlands/Ngo/Hitchin/PicardModel/`, together
with `Langlands.GroupScheme.FppfAffineModel` and
`Langlands.GroupScheme.CocycleFppfDescent` for descent of torsors from
cocycles on fppf covers.

The statement is motivated by Ngô Bảo Châu,
[*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Proposition 4.10.3 (printed p. 72).
