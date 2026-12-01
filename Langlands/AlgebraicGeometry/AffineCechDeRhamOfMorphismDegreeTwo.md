# Degree-two pullback of an actual morphism as a local pullback system

Let \(I\subset R\) be an ideal with \(I^2=0\). The corrected degree-two pullback
`LocalPullbacks.cochainTwo` of a local pullback system has correction terms:
the contraction of a one-form against the difference of the local lifts at two
vertices, and the corresponding degree-two contraction
`RelativeForms.contractDifferenceTwo`. This module records that these
corrections vanish for the system `LocalPullbacks.ofMorphism` of an actual
morphism, whose local lifts are all the same.

- `RelativeForms.contractDifferenceTwo_self`: the degree-two contraction of the
  difference of an algebra map with itself is zero. On a wedge of two one-forms
  it is a combination of two degree-one contractions of that difference, which
  vanish (`contractDifferenceOne_self`), and the wedges span the two-forms.
- `ofMorphism_cochainTwo`: for an actual morphism \(a\) over \(R\) with a
  compatible chart assignment, the corrected degree-two cochain pullback of
  its system is the ordinary pullback `pullTwoCochain` of functions, one-forms
  and two-forms.
- `h2ToDegreeTwoQuotient_exteriorCechH2Pullback`: the ordinary degree-two
  pullback `exteriorCechH2Pullback` on \(H^2\), followed by the injection
  `h2ToDegreeTwoQuotient` into degree-two total cochains modulo total
  boundaries, equals the injection followed by the corrected degree-two
  pullback `degreeTwoQuotientPullback` of the system of the morphism.
- `h2ToDegreeTwoQuotient_refinementH2`: the same statement for the refinement
  map `refinementH2`, which is the pullback along the identity with the
  refinement chart assignment (`refinementH2_eq_pullback`).
