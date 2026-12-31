# Transport of the grade kernel

The intrinsic grade kernel in a chart consists of elements of the full
fixer for which `Ad(g) X - X` lies in the strict depth lattice whenever
`X` lies in the depth lattice. This is the criterion in
[`Displacement.mem_iff`](FacetGradeKernelDisplacement.md).
Carrying a position to another transports both lattices, so
conjugation carries the first kernel into the second.

For an inherited residual group, equivariance of reduction identifies the
permutation of each grade with the intrinsic action on leading terms.
Consequently `At.gradeKernel_eq_coordinates` identifies the kernels in
the ambient group, independently of the choice of residual group.

At a position without a specified reduction, `exists_grade_model` takes
the finite image of the full fixer acting on the grades. Finiteness comes
from compactness of the fixer and openness of the kernel. The construction
`reductionOfRange` and the fixer topology give a full compact reduction.

Apply the construction at the base position and identify its kernel
with the intrinsic grade kernel. The pointwise fixer criterion
`At.red_mem_borel_iff` applies to every incident alcove. As the identity
action preserves each cut, `coordinate_kernel_le_alcoveFixer` follows.
