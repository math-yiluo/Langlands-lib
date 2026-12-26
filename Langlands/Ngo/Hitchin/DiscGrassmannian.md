# Disc modifications and the local Picard set

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.3 (pp. 41–42)
and §4.15 (pp. 84–85), uses the local Picard group of framed centralizer
torsors in the product formula. This module compares two descriptions
of its underlying set on a fixed coefficient algebra. The calculation
applies to arbitrary affine local groups, without commutativity.

Let $G$ over $S$ be flat and locally of finite presentation, let $I$
be a torsor over $U/S$, and choose a disc over $S$, a map of its
puncture to $U$ over $S$ and a point of $I$ along that map. Give an
isomorphism from the group on the disc to the base change of a group
$G'$ over the power series ring of the ground ring. `torsorClass`
sends an integral torsor with a transition from $I$ to the class of the
framed torsor in these coordinates. The frame is the image of the chosen
point under the transition.

* `framed_cancel` uses the identity on the underlying space after two
  inverse changes of group. Thus one can start with a representative of
  any class, change back and recover a transition by `transitionEquiv`.
  This proves `torsorClass_surjective`.
* `framed_eq_iff` uses fullness of the change of group functor. An arrow
  preserving frames respects the transitions by injectivity of
  `transitionEquiv`, which proves the converse direction of the
  classification in `torsorClass_eq_iff`.
* For affine $G'$, `framed_unique` applies `Loop.rigidity` in the new
  coordinates and faithfulness of the change of group. Thus each arrow
  space is a subsingleton. `discreteClasses` assembles the three
  properties into `torsorEquivalence`, an equivalence with the discrete
  category on the Grassmannian.

`Coordinates.picardEquivalence` specializes this construction to the
regular centralizer with the same flatness and finite presentation
hypotheses on the family group and affineness on its local model. Here
the puncture point comes from a section on the open.
`picardEquivalence_obj` identifies its forward map with the class of
`Coordinates.picard` used in the twisting formula. This is an equivalence
at a given coefficient algebra. It does not assert compatibility of inverse
choices with changes of algebra or the group law.
