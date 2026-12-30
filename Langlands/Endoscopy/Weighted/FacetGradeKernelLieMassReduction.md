# From relative indices to grade-kernel masses

`gradeKernelLieMass_of_steps` proves `GradeKernelLieMassStatement` assuming
`SeparatingDirectionStatement` of `FacetGradeKernelLieInputs` and
`GradeKernelStepIndexStatement` of `FacetGradeKernelStepIndex`. It uses
only the chart lattices and the rational adjoint action. The base model
supplies the group Haar measure.

The fixer inclusion needed for one short step follows from `NoCrossing`
on a positive grid for the chart coordinates. For `gradeKernel_le_fixer`, membership in a weak lattice at the first
position can be tested in an enclosing lattice at the second position, by
a condition on its grade (`NoCrossing.exists_cut` and `Gridded.detect` of
`FacetFixerSteps`). The grade kernel preserves the enclosing lattice and
acts trivially on this grade. Thus it preserves the first lattice. This
holds at every depth, and the valuation height is zero, so
`FixesRational.fixesRational` gives membership in the first full fixer.

`gradeKernelOpen` makes the grade kernel open and hence closed, so it is
compact inside the compact full fixer (`fullFixerTopology`). The rational
Lie algebra in its module topology is homeomorphic to a finite product of
copies of the field by finite Lie coordinates. Take an additive Haar
measure there. The strict depth-zero lattices are compact open by
`latticeTopology`, with positive real masses by `strict_measure_real_pos`.

For a step in a separating direction, compare the indices over the
intersections in both orders, applying the step hypothesis also in the
negative direction. `real_eq_relIndex_div_mul` for the kernels and its
additive form for the lattices give identical factors in the two changes
of mass. Their ratio is therefore constant across the step. A common
positive grid exists by `Chart.Realizes.common_grid`. The two endpoint
ratios are equal by `SeparatingSteps.constant` of `FacetSeparatingSteps`.
Clearing the positive denominators gives the stated product equality.
