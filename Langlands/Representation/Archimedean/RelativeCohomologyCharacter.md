# The compatible central weight in relative cohomology

Suppose a central group maps into the group of a Harish-Chandra pair and its
adjoint action on the Lie algebra is trivial. On the first factor of the
tensor coefficients suppose it acts by \(\chi^{-1}\). On the second factor,
its operators commute with the group and Lie algebra actions, so those
actions restrict to the subspace `characterVectors` for \(\chi\).
`tensorCohomologyCharacterMap` is the map in relative cohomology given by
including that subspace in the second factor.

Every value of a relative cocycle is fixed by the central group. Expand a
value along a basis of the first factor, using `TensorProduct.finsuppScalarLeft`
for the finitely supported coordinates in the second factor. The scalar
\(\chi(a)^{-1}\) on the first factor implies that every second-factor
coordinate transforms by \(\chi(a)\). Thus the value lies in the range of
the tensor inclusion from the character subspace.

The tensor inclusion is injective over \(\mathbb C\). Restrict the
alternating map of a cocycle to its range and apply the inverse linear
isomorphism onto the range. Injectivity and intertwining show that the
lift satisfies the relative cochain conditions and has zero differential.
Consequently `tensorCohomologyCharacterMap_surjective` lifts every class.
In particular, nonzero full tensor cohomology implies nonzero cohomology
with the prescribed weight in the second factor.
