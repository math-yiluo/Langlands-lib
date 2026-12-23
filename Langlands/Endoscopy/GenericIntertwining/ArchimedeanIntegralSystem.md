# From wall inverses to products of smooth integrals

Take all compact labels over one parabolic pair and an integral continuation
with multiplier for each ordered pair, using the exact ratios of the
representatives. `IntegralSystem` specifies the following hypotheses.

* The initial representation is unitary and its transports are admissible.
* Within one chamber the quotient has mass one and the scalar equals one
  on a nonempty open set.
* For a triple with the middle chamber between the endpoints, the product
  chart preserves the measures and the scalars multiply on a nonempty
  open set.
* For adjacent chambers given by the lifts `chamber X` and `chamber Y`,
  the two integral data are `Reversible`. This means there are
  normalizations in the two directions whose composite is the identity
  on the second space at every imaginary twist. This condition only
  concerns representatives equal to one.

These hypotheses reduce the general calculation to integral and scalar
compatibilities and a rank-one assertion. They do not identify the
measures or scalars for a particular group.

`IntegralSystem.exists_family` uses chamber induction. Translation gives
the initial case, the first normalization in `Reversible` gives the
crossing case, and `Compatible.join` gives the length-additive step.
`IntegralSystem.normalization` chooses such extensions simultaneously.
`Normalization.system` pulls any such choice to the common dual and
identifies the target representations. Its regular domains contain all
imaginary twists, and its operators there and throughout each regular
domain are continuous for the smooth induction topologies.

For an arbitrary choice, specialization uniqueness gives the diagonal
identity, the length-additive law, and the given wall inverses on the
imaginary locus. `adjacent_inverse` transports the latter to all adjacent
labels. Applying the cancellation and meromorphic uniqueness theorems
of `RegularSystem` proves `Normalization.product` at each common regular
point, with no length restriction. `Normalization.identity` holds on the
diagonal regular domain. `Normalization.inverse` needs regularity only
in the two directions in question. All three results concern smooth
operators, and hence include compact-finite sections.
