# Lifting quasi-splitness to a z-extension

`Langlands.GroupScheme.ZExtensionQuasiSplitStatement` asserts that if a
field group $G$ is quasi-split, the source $H$ of any given z-extension
$1 \to Z \to H \to G \to 1$ is quasi-split. This includes every number
field. The two connected reductivity hypotheses and central fppf exactness
are part of `ZExtension.isZExtension`.

This is a geometric consequence of Borel correspondence under central
quotients. The inverse image of a field-defined geometric Borel in $G$ is
defined over the same field. Over the algebraic closure one can take a Borel
of $H$ containing the centre, use
`CentralIsogenyBorelPreimage.isBorelSubgroup_image` and conjugate its image
to the given Borel. Containment of the kernel identifies the full inverse
image. This is the central-kernel argument behind `centralIsogenyQuasiSplitLift`
with no finiteness assumption on the kernel.
