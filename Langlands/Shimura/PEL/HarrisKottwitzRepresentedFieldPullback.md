# Represented Harris points through a connected admissible base

`representedCMConnectedClass` takes a map from a connected admissible CM
base to a representing scheme. It applies the representing natural
isomorphism and then `disconnectedClassTowerConnectedIso` to obtain the
unpointed polarized class on the base.

`representedCMFieldPointEquiv_eq_connectedPullback` computes the pointed
class of the composite of this map with an algebraically closed field point
of the base. Naturality of the representing isomorphism gives the
componentwise pullback. The naturality of the connected comparison
identifies that pullback with the unpointed pullback, which is then
evaluated at the identity of the field spectrum.

`representedCMFieldPointEquiv_eq_pulledFrame` uses
`unpointedClassTowerPullback_evaluation` to express this evaluation as the
aligned pullback of the class at the geometric point of the original base.
If that class is represented by a polarized object with a chosen Tate frame
in its level orbit, `classTowerBaseChangeAlong_field_frame` computes the
pulled class. The polarized object pulls back along the field point and the
frame is the inverse image under the Tate base-change equivalence. The base
can itself be the spectrum of a field without an algebraic closedness
hypothesis on that field.
