# Integral cocharacter lifts for place heights

In a real frame \(e\) for a based datum with cocharacter lattice \(Y\),
`InvariantCut.heightVector` sends \(y\in Y\) to the orthogonal projection
of its real vector on the fixed Levi flat, viewed inside the fixed
ambient space. `IntegralHeights` means every value of the height function
of a measured block lies in this image. This includes every class and
every integration variable, as well as indices outside the chambers.

The construction is derived from the valuation formula of
`ToralValuationHeight` and the two orthogonal projections used in the
place and face constructions.

* In an invariant frame the lift of the valuation height of a rational
  Levi element is a `heightVector`. Indeed, evaluating on any rational
  character commutes with projection to the fixed Levi flat by
  `LeviHeight.eval_projection`. The integral cocharacter representing
  the valuations therefore gives the correct evaluations, which determine
  the lift by injectivity. For a local Lie block apply this to the Levi
  component of the chosen parabolic factor. Off the chambers use zero.
* Under restriction of the action along a homomorphism the global fixed
  flat lies in the local one. Projecting the local height to the global
  flat thus gives the global projection of the same vector. Scaling by a
  place degree \(d\) replaces \(y\) by \(dy\). This proves integrality
  for `globalBlock`. The product formula adds the two cocharacter lifts.
* For a face centre \(L\) and a Levi flat \(a\), `HeightBlock.faceVector`
  composes the height coordinates with projection onto \(a\cap L^\perp\).
  `IntegralHeights.integralBase` gives `HeightBlock.IntegralBase` for
  the range of this map and any base chamber. This supplies the
  translation condition used in `LatticeTruncation`. Discreteness and
  covolume of the range are separate questions.
