# The fibre product of two auxiliary extensions

Arthur, *A stable trace formula I*, p. 82, uses a common extension
factoring through the given auxiliary extensions, and offers the fibre
product as a choice. `Langlands.Endoscopy.Global.AuxiliaryFibreProduct`
gives the group-scheme construction for two extensions. It retains the
actual product kernel and both maps on it for duality calculations.

## Passing to a component

`componentExtension` takes a global central extension, a component \(i\)
of its source, and an isomorphism from the corresponding base component
to the prescribed connected reductive \(G\). It assumes the covering map
of the derived group of the source component is an isomorphism. This
transports simple connectedness from the cover to that derived group.
Composing the quotient with the given base isomorphism preserves fppf
exactness. The equality of the underlying kernel and the global kernel
in `GlobalCentralExtension` gives the required inclusion of the specified
global torus.

## Keeping the product and its projections

For two z-extensions \(p_z:H_z\to G\) and \(p_t:H_t\to G\) with kernels
\(Z_z,Z_t\), `fibre z t` has source \(H_z\times_G H_t\) and kernel
`CommGroupScheme.prod z.Z t.Z`. This specializes `ZExtensionPullback`
to the identity of \(G\). It uses the argument of
`Langlands.GroupScheme.zExtensionMorphismDomination` with a specified
witness. The product of the two induced tori is induced. The pullback
geometry gives the central closed immersion of the product and fppf
exactness. Reductivity ascends through this torus kernel. The first
projection is surjective with central kernel, so
`HasSimplyConnectedDerivedGroup.of_centralSurjection` applies to it and
the simply connected derived group of \(H_z\).

`left_comp` and `right_comp` identify both composites to \(G\).
`isPullback` is the universal property of this square in group schemes.
`kernel_left` and `kernel_right` identify the restrictions of `left` and
`right` with the two product projections by the defining equations of
the pullback lift. The construction concerns connected groups over the
base field. It does not construct a common K-family, integral models or
an L-embedding.
