# Coherence under restriction to an analytic open

`ComplexAnalyticModuleRestrictCoherentStatement` states that a coherent holomorphic module
on the complex points of a complex scheme is coherent after restriction to an analytic open.
The theorem `complexAnalyticModuleRestrict_isCoherent` proves this using the two conditions of
`Stacks.SheafOfModules.IsCoherent`.

The proof transports local finite generating families to the open subspace. An open in this
subspace lies over a member of the ambient generating cover whenever its image lies in that
member. Restricting the generators along those inclusions gives a finite generating family on
each member of the induced cover.

For any test open of the subspace, its category of opens is represented by the slice over
that test open. The image functor identifies this slice with the ambient slice over the image
of the test open. It induces an equivalence of the module categories, compatible with
restriction, and it preserves the scalar unit, free modules, kernels and finite type.
Consequently the kernel of a test map from a finite free module is the transport of a
test kernel for the ambient coherent module.
