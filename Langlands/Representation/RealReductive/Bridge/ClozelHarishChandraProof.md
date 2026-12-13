# Proof of restriction to the Harish-Chandra module

`clozelHarishChandra` proves `ClozelHarishChandraStatement`. In finite
dimension each intertwiner space is a subspace of a finite-dimensional
space of linear maps. For irreducible unitary representations use
`RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary`. Apply
`harishChandraModuleExists` and, in the irreducible case, transfer
irreducibility using `isIrreducibleGKModule_of_isHarishChandraModuleOf`
then apply `GKModule.hasFiniteLength_of_isIrreducible`.

By `harishChandraSpace_eq_kFiniteVectors`, it suffices to check compact
finiteness of `I x`. For each `k ∈ K`, the vector `k • I x` is the image
under `I` of `θ(k) • x`, since the twist is involutive. Thus the orbit span
lies in the linear image of the finite-dimensional orbit span of `x`.
Restricting the map gives the specified linear intertwiner on the underlying
space. The admissibility and irreducibility comparisons are those of Wallach,
*Real Reductive Groups I* (1988), 3.4.10–11, printed pp. 85–86.
