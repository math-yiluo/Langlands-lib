# Projecting real heights and evaluating rational characters

This is a linear algebra ingredient of the local weight construction in
Halleck-Dubé §16.1. `LeviHeight.characterForm` evaluates a rational Levi
character on any point of the real apartment, using the torus restriction
and the coordinates of `LeviHeight.restrict`. Suppose the finite group
action comes from a surjective Galois quotient and agrees with the action
in the pinning coordinates. For an `InvariantFrame`, `eval_projection`
identifies this value with evaluation on the orthogonal projection to
`fixedFlat`, the Galois-fixed central subspace of the Levi.

First, `restrict_coroot` proves that a rational character pairs to zero
with every Levi coroot. After scalar extension its torus restriction is
fixed by the normalizer element realizing the corresponding reflection.
Subtracting the reflected weight and applying the coroot functional gives
twice the desired pairing equal to zero in the integers.

Second, `restrict_fixed` uses the compatibility of base change with the
Galois action to prove invariance of the weight. Hence its pairing kills
each Galois difference of cocharacters. Together these computations
annihilate `centerRelations`. By `InvariantFrame.relation_space`, the real
span of the images of these relations is the orthogonal complement of
`fixedFlat`. The difference between a vector and its projection lies in
this complement, so applying `characterForm` gives the claimed equality.
