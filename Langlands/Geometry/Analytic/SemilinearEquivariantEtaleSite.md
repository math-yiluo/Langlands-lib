# The étale site of a continuous semilinear action

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript, §1.1, printed and PDF pp. 1–3, works with Hausdorff
analytic spaces whose automorphisms can act on their ground fields.
Section 1.2, p. 3, defines the equivariant étale site. An equivariant étale
arrow to the given space is a test object, and a family covers when it covers
after forgetting the action.

Lean takes `G` to be a group equipped with an arbitrary topology.
`SemilinearGSpace G` is the full subcategory of actions in `SpaceOverField`
whose underlying spaces are Hausdorff and whose actions satisfy
`IsContinuousSemilinearAction`. For each presented affinoid domain with a
greatest chart, each bounded test function, and each positive tolerance,
the predicate requires the near-identity test to hold on a neighbourhood
of the identity. A discrete topology makes every action satisfy the
tests because the identity satisfies every test.

Restriction takes a continuous homomorphism \(H\to G\) of groups equipped
with topologies. It pulls back the neighbourhood in each test along that
homomorphism. The interpretation for Berkovich §1.1 uses topological
groups and the indicated affinoid probes. Comparison of those probes
with the source's general compact-domain criterion is a separate
assertion.

`SemilinearEquivariantEtaleSite X` consists of equivariant triangles over `X`
whose structural arrows satisfy `varyingFieldEtale`. This property allows
transport of an ordinary étale arrow along isomorphisms in the varying-field
category. `SemilinearGSpace.forgetOver` takes the underlying ordinary
triangle, preserving its field data. The precoverage is the inverse image of
the ordinary jointly surjective precoverage along that functor, and
`semilinearEquivariantEtaleTopology` is the topology it generates. Restriction
along a continuous group homomorphism preserves and reflects the covering
families since it leaves their underlying triangles unchanged.
