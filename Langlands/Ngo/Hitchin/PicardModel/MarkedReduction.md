# Comparing Picard components by a finite mark

Let \(i:J\to K\) be a homomorphism of smooth affine commutative group
schemes on \(X\) over an algebraically closed field. Suppose \(K\) has
geometrically connected fibres. Let \(Z\to X\) be any marking with \(Z\)
finite flat of finite presentation over the field. The auxiliary criterion
`MarkedReduction.bijective` proves bijectivity on Picard components under
two hypotheses.

* `FibreLifts` asks for a reduction over the entire parameter scheme of
  every family of \(K\)-torsors framed along the marking. At each rational
  parameter the reduction must admit a frame mapping to the given one.
  A global lift of the frame (`Lifts`) suffices by `fibreLifts_of_lifts`.
* `Determines` asks that the two source torsors of any two reductions of
  a fixed \(K\)-torsor on \(X\) be isomorphic whenever they admit frames
  with the same image along \(Z\).

For a family of target torsors over a connected test scheme, pass to the
smooth frame cover `FiniteMarks.cover`. This cover has geometrically
connected fibres and carries a universal frame. The first hypothesis
supplies a family of reductions on that cover.

To see that the family realizes every rational reduction, take such a
reduction and choose a frame on it. A frame exists because the scheme
of sections along the finite mark is smooth and surjective over the
algebraically closed field. Map this frame into the target torsor. By
universality it comes from a point of the frame cover over the given
parameter. `compareFiber` identifies the iterated pullback of the target
with the direct pullback, compatibly with projection. The chosen frame
and a frame supplied by `FibreLifts` now have the same image. The second
hypothesis identifies the source torsors. This gives `exhaustive`, so
`ConnectedReductions.of_smooth` and `ConnectedReductions.bijective`
apply. The criterion leaves the construction of the marking and both
geometric hypotheses to applications.

## A variant with sections over a cover

`MarkedReduction.bijective_of_covers` proves the same conclusion from two
other hypotheses. These hypotheses replace a frame of the reduction by
local sections of it.

* `CoverLifts` asks for a reduction over the entire parameter scheme of
  every family of \(K\)-torsors framed along the marking. It also asks for
  sections of the reduced torsor over a flat surjective cover, locally of
  finite presentation, of the family of curves. The image of these sections
  in the target torsor must extend the given frame: on every test object
  mapping both to the cover and to the marking, the two maps agree.
* `AdaptedDetermines` asks for the following, for reductions \(P\) and
  \(R\) of a fixed \(K\)-torsor on \(X\). Suppose \(P\) carries sections
  over such a cover whose images extend a frame \(m\) of the target, and
  \(R\) carries a frame whose image is \(m\). Then \(P\cong R\).

The proof of `connected_of_covers` follows that of `connected`. At a
rational parameter, the private lemma `fibreCover` pulls the cover and its
sections back to the fibre. This gives a cover of \(X\) with sections of
the fibre of the reduction whose images extend the fibre of the universal
frame. `exhaustive_of_covers` then compares these with a frame of a given
rational reduction, using `AdaptedDetermines` in place of `Determines`.
