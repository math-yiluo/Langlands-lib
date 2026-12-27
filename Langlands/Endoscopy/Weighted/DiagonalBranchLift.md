# Restricting the finite toral lift to an auxiliary branch

A `BranchLift` consists of a regular local toral vector above the invariant
values of a branch and a restriction homomorphism to the finite splitting
group. Its projection to the unramified group must be the prescribed deck
action followed by the twisting homomorphism. The vector must transform
according to the restricted global action on the character lattice.

`branchLift_nonempty` constructs these data when the tuple is a system of
sections for the jet. On the first chart, extend the branch embedding along
the finite splitting field and apply it to the generic vector. Its image
is the required invariant point by the evaluation of basic generators.
The deck projection and the evaluation rule follow from restriction.

On the second chart, use the embeddings `otherChart` and `otherBase` to
present the same fields as fraction fields. The two deck projections agree.
The change of trivialization replaces the vector by `infinityVector`, whose
image in the second chart is given by `infinityVector_image` using the
gluing of the sections. Its scalar factor is nonzero and is fixed by every
splitting field automorphism over the quotient, since the deck group fixes
the chart parameter. This proves regularity and the same evaluation rule
before applying the branch embedding.

`BranchLift.localAction` gives the resulting endoscopic toral action. When
the Weyl order is a unit, `BranchLift.orbit` identifies the orbit of the
vector with any regular parameter represented by these invariant values.
Indeed regularity makes the discriminant nonzero, and a regular fibre consists
of one Weyl orbit.
