# Openness of the kernel of the action on all grades

`gradeKernelOpen` proves `GradeKernelOpenStatement` from `FacetFixerImage`.
It applies at every position of a realized normalized chart under the given
characteristic and rank assumptions.

The grade kernel is the image in the rational points of the kernel of the
full fixer's permutation action on all grades. In `FacetModelImage`,
`Chart.Coordinates.gradePerm_ker_eq` identifies its underlying set with the
fixer elements preserving leading terms at every depth. In that description,
for each lattice vector \(X\) and its translate \(Y=gX\), the leading terms
of \(Y\) and \(X\) agree. The realization supplies the range equalities that
identify these leading terms with elements of the common grades.

Rewriting by this set equality gives exactly the openness assertion
`kernelOpen` of `FacetKernelOpenProof`. In particular, the argument uses
openness for the simultaneous condition over all rational depths.
