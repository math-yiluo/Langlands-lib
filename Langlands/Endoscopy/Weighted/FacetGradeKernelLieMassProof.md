# Grade-kernel masses and strict depth-zero Lie lattices

`gradeKernelLieMass` proves `GradeKernelLieMassStatement` from
`FacetGradeKernelVolumeInputs`. For the two positions in the statement
it provides an additive Haar measure on the rational Lie algebra. The
grade-kernel volume at either position, multiplied by the measure of the
strict depth-zero Lie lattice at the other, gives the same real number.
The group measure comes from the given base model.

Apply `gradeKernelLieMass_of_steps` of `FacetGradeKernelLieMassReduction`
with `separatingDirection` of `FacetSeparatingDirectionProof` and
`gradeKernelStepIndex` of `FacetGradeKernelStepIndexProof`. The first
input supplies invariant integral directions whose distinct weights stay
distinct modulo the residue characteristic. `FacetSeparatingSteps` reduces
the comparison to short steps in these directions. For each step the
second input equates the relative indices of the two grade kernels and
the two strict lattices. Applied in both orders, these equalities imply
that the group and Lie masses change by the same factor. The reduction
propagates the equality of their ratios along the subdivision and clears
the positive lattice masses at the endpoints.
