# Two comparisons between group and Lie lattice indices

These are internal statements motivated by the computation of the indices in
`IwahoriIndexStatement` in `FacetHeckeFormula`. They concern one chart
realizing a transport. The group comparisons and the wall product also
assume normalization by words and Waldspurger's good-prime and rank
hypotheses. All five statements are given here without proof.

Write \(K_v\) for the full fixer of a point and \(L_v\) for its rational
Lie lattice at depth zero. In both settings `H.relIndex J` counts the cosets
of \(H\cap J\) in \(J\). The order of the arguments matters.

* `Iwahori.part` selects the vectors in the depth-zero grade with zero
  toral component and root support in a prescribed set. `Iwahori.toward`
  selects the roots strictly increasing toward another point.
  `WallProductStatement` says that for a position \(z\) and a regular
  position \(p\), the product of the parameters of all walls containing
  \(z\) counts the vectors in that part for the roots increasing toward
  \(p\). The motivation is the square root in `Transport.wallParam` and
  the pairing of opposite root directions.
* `LatticeStepStatement` is the local Lie algebra calculation. Suppose
  \(v,q\) are positions with `NoCrossing` for a grid containing all
  finite rational coordinate valuations and \(v\) belongs to the open
  segment from a toral point \(p\) to \(q\). The index \([L_v:L_v\cap L_q]\)
  should count the part of the grade at \(v\) increasing toward \(p\).
  Exactly these root directions have more stringent bounds at \(q\).
* `FixerStepBoundStatement` considers three positions \(p,v,q\) with
  \(v\) in the open segment from \(p\) to \(q\). For a positive denominator
  bounding all rational coordinate valuations, assume `NoCrossing` from
  \(v\) to \(q\) as in `FacetFixerSteps`. The proposed inequality is
  \[
  [K_v\cap K_p:K_v\cap K_p\cap K_q]\le [L_v:L_v\cap L_q].
  \]
  The condition at \(p\) records the incoming direction. It is important
  even when the segment following \(v\) is very short. The inequality is
  designed to be multiplied along a subdivision.
* `CocharacterIndexBoundStatement` concerns positions \(p,q\) whose
  displacement on the roots is that of an integral cocharacter invariant
  under all transport weights. For any compact open subgroup \(J\) and
  coordinates, it asks for a rational group element \(g\) conjugating
  \(K_v\) onto \(K_{v+q-p}\) for every toral point \(v\), with
  \[
  [L_p:L_p\cap L_q]\le [J:J\cap gJg^{-1}].
  \]
  Only root differences enter the split bounds defining the fixers.
  Allowing arbitrary central displacements lets one apply this comparison
  to a multiple of the segment joining two positions. The lower bound is
  motivated by restricting the group comparison to the contracting
  directions of a cocharacter.
* `AlcoveIndexStatement` compares the directed index of the two full
  pointwise alcove fixers at regular positions with the corresponding
  directed depth-zero lattice index. It is intended to combine the two
  bounds by extending a segment to an integral displacement. It allows
  arbitrary regular endpoints, whether or not a lift between them is given.
