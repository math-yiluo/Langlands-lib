# The Picard class at one puncture

Work on the curve family of `PicardFrameLoops` with a smooth separated
curve over a perfect field, a finite set of closed marks, formal
coordinates, and the affine, flat, locally finitely presented commutative
centralizer. Write \(B\) for a Picard torsor, \(U\) for the complement
of the marks and \(w\) for a section of \(B\) over \(U\).

For a mark \(x\), let \(D_x\) be the coordinate disc and let
\(i_x:D_x^\times\to U\) be the map from the puncture. Given a point
\(y\in B(D_x^\times)\), `discFrameClass` is the Grassmannian class
of the restriction \(B|_{D_x}\) framed by \(y\). Here the group on
the disc is identified with its pullback to the disc over the identity
test algebra by the canonical pullback comparison.

`frameLoops_apply` computes the component of `frameLoops` as

\[
  \operatorname{frameLoops}(B,w)_x =
  \operatorname{discFrameClass}_x(B,i_x^*w).
\]

Thus the local class with this choice of disc depends only on the
torsor and the puncture point. In particular it is independent of
the integral reference frames of the Higgs bundle.

The formula follows by evaluating the open identification from
`openFrameEquiv` on the reference section. The inverse laws for
trivialization by a section and pullback adjunction return \(w\)
after projection. `DiscFrames.directTorsor_point` computes the first
projection of the resulting puncture point, and its second projection
is the inclusion in the disc. The pullback property identifies this
point with `discFramePoint` of \(i_x^*w\). Finally `torsorDisc`
compares the indexed modification with this direct restriction.
Applying the discrete local classification to the comparison gives
the claimed equality.
