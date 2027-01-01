# The particular pinning and the frame

`ParticularAlignmentStatement` compares the pinned model of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.2, pp. 379–382, with the framed parameters of vol. 2,
VII.1.1, p. 749. It spells out the change of origin used in studying
central classes in VII.3.3, p. 790. This is a derived statement.

Fix a host `h`, a pinning `p` of it, and a model `M` in a frame `A`
for the given twisted inner form `D`. Choose a geometric root datum `Q`
of the frame torus and a base stable both under its twist permutation
and under the ordinary action of Galois on absolute roots. The latter
condition uses `Q.orbitOf` to write the base in the indices of the
frame. This is the action before any Weyl correction attached to a
parameter.

The conclusion is existence of an `Alignment`. There is a single
geometric element `x` such that the geometric group isomorphism of `D`
followed by conjugation by `x` identifies the two tori. The isomorphism
of tori carries roots and coroots to those indexed by `index`, preserving
the specified bases and the pairing. The index map intertwines the
pinned twist at `h.a` with the frame twist and intertwines the ordinary
Galois actions. When `p` comes with `Pinning.Compatible`, its factors
can thus be read through the projections of the given restriction of
scalars.

On geometric centres, inner conjugation disappears. The multiplicative
equivalence `centres` takes values in the central subgroup of the frame
torus, induces the original `D.groupIso` on points, and respects the
twists. The image of the rational marked point after twisted conjugation
by the same `x` is the inclusion of a central torus element `origin`.
For a geometric central element `z` on the original group, the translated
point for `z` times the marked point is the inclusion of
`centres z * origin`. Presenting this class at torus parameter one gives
the conorm of that product. The class of `origin` modulo central twist
differences is fixed for `M.origin`, which includes the displacement of
the chart under Galois.

The comparison is motivated by transporting a rational pinned pair to
the chosen stable based torus. The two automorphisms preserving the
transported pinning have the same diagram action, so the displacement
of their marked points is central. The displacement and its fixed
class are part of the assertion. This module gives no proof.
