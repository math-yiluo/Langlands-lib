# Refining grade-kernel cosets preserves the height law

`kernelRefinement` proves `KernelRefinementStatement` of
[FacetHeightLawInputs](FacetHeightLawInputs.md). It applies
`kernelRefinement_of_specialLift` to `kernelSpecialLift`.

The grade kernel acts on the chosen enclosing grade, and the kernel of
this restricted action in the ambient group is the joint kernel.
The lifting theorem represents each permutation in the restricted image
by a grade-kernel element fixing the base position. Such a representative
lies in the integral points, so multiplying on the right by it preserves
the height. The coset averaging argument in
[FacetKernelRefinement](FacetKernelRefinement.md) then gives equality of
the two normalized measures of each height fibre for every translate.
