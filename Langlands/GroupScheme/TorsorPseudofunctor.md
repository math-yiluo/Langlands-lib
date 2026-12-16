# The pseudofunctor of fppf torsors

Let \(G\) be a group scheme over \(S\). For \(X \to S\), the groupoid
`Fiber G X` consists of left fppf torsors under \(G_X\) represented by
schemes, with equivariant isomorphisms as arrows. For \(f : X \to Y\)
over \(S\), `reindex G f` first pulls back a torsor along \(f\), then
uses the canonical comparison \(f^*G_Y \simeq G_X\) to transport its
action. This accounts for the chosen pullbacks in the category of schemes.

`reindexId` and `reindexComp` use the identity and composite pullback
isomorphisms for torsors. Equality of the group comparisons is checked
after projecting the pulled-back groups to the original group. On
torsors, `hom_ext_projection` reduces equality of maps into a restriction
to equality after composition with its projection. Naturality and the
associativity and unit laws follow by composing these projections,
including the transports along equalities of arrows in the slice.
This gives `pseudofunctor G`. Applying `PseudofunctorHomLift.homLift`
to its arrows gives `classifying G` with both category universes
\(u+1\) for \(S\) in `Scheme.{u}`. Its fibres are still groupoids.

`ClassifyingStackStatement` asserts that for every \(S\) and every
\(G\) affine over \(S\), `classifying G` is a stack for the topology
`Scheme.fppfTopology.over S`. This includes descent for arrows and
effectiveness of object descent. The affineness hypothesis is motivated
by `FppfTorsor.affine`, which places the underlying schemes in the
scope of effective descent for affine morphisms. Equivariance and the
action and torsor identities can then be tested locally. The module
formulates this descent assertion and proves the pseudofunctor laws.
