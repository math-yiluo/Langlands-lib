# Separatedness of smooth groups with geometrically connected fibres

`Langlands.GroupScheme.SmoothConnectedSeparatedStatement` asserts that a
smooth group scheme with geometrically connected fibres over any scheme
is separated over that scheme. There is no commutativity or finiteness
condition beyond smoothness. This module states the proposition.

The internal motivation is the geometry of the neutral component in the
study of Chevalley ranks. Separatedness gives quasi-separatedness for
finite presentation arguments and is a hypothesis in the direction of
`dvrGenericAffineness` that gives affineness from generic affineness.

The statement arises from a neighbourhood argument. Locally on the base,
take a separated open neighbourhood of the unit, intersect it with its
inverse and multiply two copies. Smoothness makes this an open map, and
`RelativeIdentityComponent.fiberι_mem_range_product` gives the covering
property when each fibre is connected. The preimage of the unit is the
graph of inversion on this neighbourhood, hence closed by separatedness.
