# Lifting a grade-kernel action by a torus representative

Theorem `kernelSpecialLift` proves `KernelSpecialLiftStatement` of
[FacetKernelRefinement](FacetKernelRefinement.md). It applies
`kernelSpecialLift_of_inclusionTorusAction` to `inclusionTorusAction`
from [FacetInclusionTorusActionProof](FacetInclusionTorusActionProof.md).

Let \(a\) belong to the smaller compact and act trivially on its grades.
By `subsystemLatticeStatement`, the chart inclusion restricts the enclosing
coordinates to the smaller ones. Equivariance (`embed_action`) now shows
that `i.map a` fixes every vector in the image of each smaller grade.
Apply the torus action theorem to `i.map a`. It supplies an element of
the enclosing compact on the torus with the same action on every enclosing
grade.

The lemma `exists_gradePerm_lift_of_onTorus` transfers that action to an
element \(x\) of the smaller compact fixing the base position and acting
trivially on all smaller grades. The first components of the joint
permutations of \(x\) and \(a\) are thus both the identity. Evaluating the
equality of the enclosing actions at the chosen depth gives equality of
their second components.
