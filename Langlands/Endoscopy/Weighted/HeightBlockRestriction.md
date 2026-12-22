# Successive face restrictions of height blocks

The Levi splitting in Halleck-Dubé, Lemma 16.14, equation (16.2.2),
can be applied at an intermediate Levi. This module derives the
compatibility of the required face calculations with passage to that
Levi in the finite root arrangement.

`HeightBlock.restrictFace Q` keeps each measured orbit and its density.
Its height at a chamber `P` in the Levi arrangement is the original height
at `Q ∪ P`. The face weight identity in `CentralizerWeight` expresses
`faceTerm` as the hull weight for this restricted block times the density.
Integration and summation give `faceValue_eq_value`.

If `S` is a face in the Levi arrangement, `union_mem_faces` realizes
`Q ∪ S` by a small positive perturbation of a vector for `Q` toward one
for `S`. The roots vanishing on the combined face are exactly those
surviving both restrictions. Applying the hull formula twice, associativity
of union identifies the heights. Thus `faceTerm_restrictFace` identifies
the terms pointwise, and `faceValue_restrictFace` identifies the integrals
summed over the classes.

`Admissible.restrictFace` uses this pointwise equality for integrability
and restriction of positive orthogonal sets for positivity. Finally,
`LeviRootRow.Descends.restrictFace` transports the larger row's descent
to a lower row whose root set is the Levi root set of `Q`. It retains
the same function of Levi indices.
