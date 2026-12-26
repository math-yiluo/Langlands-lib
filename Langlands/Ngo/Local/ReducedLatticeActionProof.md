# The action of the discrete lattice on the reduction

`reducedLatticeAction` proves `ReducedLatticeActionStatement`, isolating
the action used in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§3.4, p. 43.

## Realizing the discrete group

The construction in `LatticeScheme` adapts the coproduct and group
operations of `Langlands.GroupScheme.ConstantFinite` to an arbitrary
group in the universe of the base scheme. Take the coproduct of copies
of the base indexed by the group (`LatticeScheme.space`). Its structure
morphism is étale (`LatticeScheme.group_etale`). After base change to
any scheme over the base the summands still form a disjoint open cover,
so the pullback is a coproduct. This gives
`LatticeScheme.componentsColimit` for possibly infinite groups and hence
a way to assemble morphisms (`LatticeScheme.extend`) and check identities
one summand at a time (`LatticeScheme.component_ext`). The group law
`LatticeScheme.groupObject` translates each summand by the label, and
`LatticeScheme.group` is the resulting group scheme. A map from a
connected test factors through exactly one summand, giving the desired
group of field points (`LatticeScheme.points`).

## Restricting translations

For a natural endomorphism of the fibre functor, consider its value
on an affine chart of the scheme representing the reduction. This
value factors through a stage. Since the chart is reduced, that
factorization already exhibits a point of the reduction. The point is
unique and represents the endomorphism on every test mapping into
the chart. The chart maps thus coincide on overlaps and glue
(`ReductionMaps.lift_map`).

To check the glued map on a general affine test, place its image and
the prescribed image in a common stage. Pull back the chart cover to
the test and refine by affines. The two maps to the common stage agree
on these pieces by naturality and injectivity of the stage maps, so
they agree globally. This argument works for nonreduced tests as well.

Apply this construction to the Picard translations
(`ReductionMaps.action_maps`). The action laws on affine tests imply
identities of morphisms by injectivity of the reduction map and an
affine cover. Assembling the resulting morphisms on the summands with
`LatticeScheme.extend` gives the scheme action; its unit and
associativity laws are `LatticeScheme.extend_unit` and
`LatticeScheme.extend_assoc`. On an affine test, a constant point
followed by the action is the corresponding morphism of the family
(`LatticeScheme.lift_point_extend`), which gives the required
compatibility with translation.
