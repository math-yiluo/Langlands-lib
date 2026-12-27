# Transport of ordinary cap pairings on fibres

Consider the degree-lowering cap maps of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §§7.4.6–7.4.9, on schemes with Noetherian underlying
space. To compare them along a change of base one can separate a question
about fibres of modules from a question about ordinary cohomology of
complexes.

For any module pairing $f:T\otimes M\to N$, `capSections.value` is the
bilinear map on geometric fibres characterized by its value on sections
on a common neighbourhood (`value_germ`). The proof of `value_map`
represents both inputs on one such neighbourhood and uses naturality of
`capSections`. In particular, the map on fibres factors through the
pairing for the identity of $T\otimes M$ by applying the fibre map of
$f$ (`value_tensor`).

Let $F$ be a lax monoidal functor between the two module categories. For
an isomorphism from evaluation at $x$ to evaluation at $y$ after $F$,
`capSections.PreservesTensors` asks that the identity pairing correspond
to the pairing for the tensorator of $F$. Given this compatibility,
`PreservesTensors.transport` transports a pairing through maps on the
two inputs and the output whenever the square of module maps commutes.
The proof factors through the identity pairing and uses naturality of
the isomorphism. The compatibility with tensor products is a hypothesis.

`derivedCap.value_of` computes the action on a homogeneous summand by
`value` of the ordinary pairing. For a class lifted from the shifted
unit, `derivedCap.value_class` identifies the latter map with the
ordinary stalk map of `capGenerator` by cancelling the inclusion of the
output summand in the formula of `CapEvaluation`.
