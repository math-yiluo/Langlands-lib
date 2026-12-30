# The local Langlands correspondence for real tori

`realTorusLLC` proves `RealTorusLLCStatement` by taking the correspondence
of `realFamily` as the witness for the unique existential. This family
uses `MW.realWeilProjection` and `realReciprocity`. Its underlying map is
`realCorrespondence`, constructed by descent from signs and norms.

The field `realFamily.normalized` proves the two parts of
`IsNormalizedTorusLLC` by `realCorrespondence_normalized`.

* `real_isNaturalCorrespondence` gives the ordinary correspondence for
  each torus and naturality under morphisms of tori. The ordinary result
  includes surjectivity, fibres equal to classes modulo coboundaries, and
  the equivalence of unitarity with boundedness.
* `real_isInducedNormalized` identifies evaluation at the reciprocity
  point with evaluation of the cocycle on the cocharacter indexed by
  the inclusion. For the complex extension the norm point has inclusion
  coordinate \(u\) for \(u\in\mathbb C^\times\). For the base field it
  has coordinate \(u\bar u\), and the sign point has coordinate \(-1\),
  the image of \(j\). The cocycle identity combines the evaluations on
  \(u\) and \(j\).

Finally `realFamily.unique` gives equality of every normalized
correspondence with this witness. It applies `normalized_real_eq` using
`realReciprocity_abelianization`. Every real point decomposes as a sign
times a norm. Both factors are images of points of induced tori, so
naturality and the prescribed induced evaluations determine the character
on every real point.
