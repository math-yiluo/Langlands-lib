# Weyl transport of bounded classes

In the transfer sum of Arthur, *A stable trace formula I*, §8,
(8.1), p. 105, each transfer factor multiplies the weighted orbital
integral of the corresponding class. To move such a sum between Levi
positions we need a single class identification for both quantities.
This module gives an internal criterion for the ordinary integral and
applies it to the test comparison of `AddedProductPairs`.

`boundedAt` is the type of bounded classes at the added places for a
Levi index, including the full group at `⊤`. `boundedValue` evaluates
`orbitalAt` on the disjoint union of these types. An `OrbitalAction`
is an action of the original Weyl group on this union, compatible with
projection to the Levi index and preserving `boundedValue` on a set
of generators. These are hypotheses on the action and normalization.

`invariant` extends the equality to the generated subgroup. The inverse
step applies the equality at the inverse translate. When \(w i=j\),
`classes` restricts the permutation for \(w\) to the two fibres and
identifies each fibre with its class type. `classes_spec` checks the
result on the disjoint union, so `orbital` follows from `invariant`.

The lift specifying the base position of the product orbit may act
nontrivially on classes. `translate` multiplies the lift for a position
on the right by the inverse lift for the base. `translate_spec` uses
equivariance of the Levi index to show that this element carries the
base Levi to the desired Levi. `atPosition` and `atPosition_orbital`
apply the fibre calculation to this element.

`Pullbacks.ProductPairs` asks for covering added test pairs at the
transported label with lifts to a reference row under `atPosition`.
Given the ordinary integral comparison at the base, `measured_of_pairs`
uses `Common.measures_of_pairs` for the transfer comparison and
`atPosition_orbital` for the weighted integral. Both comparisons use
the reference class map followed by `atPosition`.
