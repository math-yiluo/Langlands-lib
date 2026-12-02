# Pullback of twisted modules

`Pinching.Map` is a morphism between two pinching diagrams with the
same branch indices. It commutes with the maps from the components
and with both branch maps for each node. A family of component functions
in a twisted module pulls back to a family satisfying the twisted
relations for the pulled-back node units. The resulting map to the
pushforward of the target module gives the pullback comparison
`Pinching.Map.pullbackHom` by adjunction.

When both diagrams satisfy the function equalizer, a local generator
with unit components pulls back to a generator with unit components.
Such generators show locally that the comparison is an isomorphism.
`Pinching.Map.pic_map` expresses that comparison in the Picard groups
when the twisted modules are invertible. This is the naturality of
the branch-ratio construction used to specialize the universal
line bundle.
[Proof of the kernel statement](../NodalPicardKernelProof.md)
