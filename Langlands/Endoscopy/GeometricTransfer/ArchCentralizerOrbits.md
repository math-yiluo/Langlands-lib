# Unipotent orbits in a twisted centralizer

Mœglin–Waldspurger, vol. 1, I.5.2, p. 121, impose finite rational conjugacy
support on geometric distributions and consider support over a finite union of
semisimple rational classes. `CentralizerRepresentatives` records the unipotent
classes needed to pass between these two finiteness conditions. It consists of a
finite set of rational unipotents centralizing a given point, meeting every such
class under conjugation by the full rational centralizer.

Let the group be connected reductive in characteristic zero, and suppose the
twist has finite geometric outer order. `exists_centralizer_model` realizes the
centralizer of a twisted semisimple point as a smooth affine group by closed
representability of the fixed subgroup and Cartier smoothness. The theorem
`twistedCentralizerReductive` gives a connected reductive identity component
with a closed embedding into the ambient group.

In `unipotent_neutral`, let $x$ be a unipotent point in the centralizer. Lift it
to the full centralizer by `schemeCentralizer`. Some positive power $x^n$ lifts
to a rational point $y$ of the identity component by the action on the finite
set of scheme components. A closed matrix representation of the ambient group
restricts to a closed representation of the identity component. The matrix of
$y$ is unipotent, so $y$ is unipotent. Take its rational unipotent $n$th root
in the identity component. Its image is unipotent and has $n$th power $x^n$,
so uniqueness of unipotent roots in the ambient group identifies the image with
$x$.

Over an `RCLike` field, `CentralizerRepresentatives.exists_reps` maps the finite
family from `UnipotentRepresentatives.exists_reps` for the identity component
into the ambient group. The conjugators map into the full centralizer.
`OrbitRepresentatives.ofSemisimple` chooses these families over a finite set of
rational representatives in a semisimple set. This yields the input to
`OrbitRepresentatives.finiteOrbits` in `SemisimpleSupport`.
