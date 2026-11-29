# Analytic spaces with varying ground fields and operator groups

`SpaceOverField.SpaceWithOperators` implements Berkovich's category
`𝒜n^op` for Hausdorff analytic spaces with the continuity tests of
`SemilinearGSpace`. Each object has a topological operator group `G` and an
object of `SemilinearGSpace G`: an action of `G` on an object of
`SpaceOverField` whose underlying space is Hausdorff and which satisfies
`IsContinuousSemilinearAction`. The analytic automorphisms may act
nontrivially on the ground field. The operator groups lie in a universe
independent of those of the fields and spaces.

The continuity condition is the one stored in `SemilinearGSpace`. It tests
near-identity behaviour on presented affinoid domains with a greatest
chart. Berkovich calls an action continuous when the homomorphism to the
automorphism group is continuous for the topology defined by all compact
analytic domains and their analytic functions. This module does not compare
the two conditions. Its category is therefore Berkovich's category with
the Library's probe condition as the meaning of a continuous action.

A morphism `Y(H) ⟶ X(G)` consists of a continuous homomorphism
`ν : H ⟶ G` and an analytic morphism `f : Y ⟶ X` with
`ρ_Y(h) ≫ f = f ≫ ρ_X(ν(h))` for all `h : H`. The analytic component is
the actual map in `SpaceOverField`, with its isometric field embedding
and localized map to the extension of the target. Identity and
composition are componentwise. The functors `toTopologicalGroup` and
`forget` recover the group and analytic components.

For `ν : H ⟶ G`, `resObj X ν` restricts the action along `ν`.
`resLift X ν` has group component `ν` and analytic component `𝟙 X`.
Given a map into `X(G)` whose group component factors through `ν`, its
factor through `resLift X ν` uses that group factor and the same analytic
map. The two components determine the factor uniquely. This proves
strong cartesianness and gives the `Functor.IsFibered` instance.

`fiberEquivalence G` identifies the fixed-group category
`SemilinearGSpace G` with the fibre of `toTopologicalGroup` over `G`.
Its forward functor retains the action and puts the identity of `G` on
each arrow. A fibre arrow has that group component, so its analytic
component recovers a fixed-group equivariant arrow. Every fibre object
recovers its action by transporting along its equality of operator
groups.

`conjugationAction X` extends the original action to automorphisms of
`X(G)`. Its value at `g` has group component `h ↦ g h g⁻¹` and analytic
component `ρ_X(g)`. In the equivariance equation both composites are
`ρ_X(g h)`. The arrows `discreteLift` and `underlyingLift` are the
restrictions along `G_d ⟶ G` and `{1} ⟶ G`, respectively, with the same
analytic space and ground field.

## Source

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*,
unfinished manuscript, 1995–1996, §1.1, pp. 1–3. The definition of
`𝒜n^op`, the conjugation action, and the assertion about fibres are on
pp. 2–3. The discrete and trivial group restrictions are Example 1.1.3
on p. 3. The registered source is
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`.
