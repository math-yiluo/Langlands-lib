# Test algebras for local approximation

Ngô §3.5.1 compares a local action after extending the finite constant
field with that of a nearby parameter over the extended disc. The
following test functors implement the changes of coefficients. Their
construction works for fields $k_v$ and $k'$ over $k$ without finiteness.

For a $k'$-algebra $R$, `DiscScalars.oldTests` first views $R$ as a
$k$-algebra and then forms $k_v\otimes_k R$ as a $k_v$-algebra. This is
how the base change to $k'$ of a Weil restriction from $k_v$ is evaluated.
`DiscScalars.tests` forms the same ring with the algebra structure over
$k_v\otimes_k k'$ given by tensoring the structure map of $R$ with the
identity. Naturality follows on pure tensors, hence by additivity.
`testsIso` identifies the first construction with the second followed
by forgetting to $k_v$, using the identity ring map in both directions.

`DiscScalars.series` maps $k_v[[t]]\otimes_k k'$ into
$(k_v\otimes_k k')[[t]]$ by coefficient extension on the first factor
and constants on the second. Its restriction to $k_v[[t]]$ gives the
coefficient map, so `probe` is a morphism over the original disc.

`Picard.FunctorAction.whisker` evaluates an action on changed tests.
Whiskering an equivariant isomorphism preserves equivariance pointwise.
A natural isomorphism of tests gives an equivariant isomorphism by the
naturality of the action. The operations `ActionIso.trans` and
`ActionIso.symm` compose and invert the group and space isomorphisms
and verify the corresponding action identities.
