# Local commutators on the canonical quotient

`KPLocalCommutatorsTrivial` means that every commutator in any single local group outside a common finite set acts trivially on the indicated subspace of the canonical quotient $L^2$ space for the general linear group.

For a closed subspace invariant under right translations, `KPLocalCommutatorsTrivial.global` proves that every adelic commutator acts trivially. First, for vectors with continuous invariant representatives, a right translation fixes the vector precisely when it preserves the function pointwise. This follows by the almost everywhere formula for translations and uniqueness of continuous invariant representatives. Left invariance includes the rational points, so the propagation theorem in `KPLinearCommutators` applies. Finally `exists_canonicalL2ContinuousRepresentative_close` approximates any vector by such vectors within the same subspace, and the fixed space of each translation is closed.

`KPLocalCommutatorsTrivial.commute` applies the result to the vector translated by $ba$ and uses $ab=[a,b]ba$ to interchange the two right translations. These implications leave the local hypothesis to be established for the subspaces of interest.
