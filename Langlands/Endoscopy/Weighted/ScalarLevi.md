# Extension of a local Levi datum

Let $K/F$ be an algebraic extension of nonarchimedean local fields with
compatible scalar maps on valuation rings and separable closures. Assume that
the extension of separable closures is algebraic and that every absolute
Galois element of $K$ restricts along the given embedding to an element over
$F$ with the same image in the finite unramified quotient.

For an integral `LocalLevi` datum $C$, `LocalLevi.scalarExtension` constructs
a local datum over $K$ for the original action on the based datum and the
same set of Levi roots. The groups, the Levi inclusion, the ambient integral
model and the isomorphism of tori are obtained by base change. Reductivity on
the special fibre follows from `LocalLevi.reductive_baseChange`. The
parabolic charts are chosen using `LocalLevi.charts_baseChange`, which uses
the integral torus of the original datum. Closedness follows by two base
changes of the original maximal torus inclusion.

`ScalarPinning.extend` transports both pinnings, and `ScalarPinning.coordinates`
transports their root datum coordinates. Naturality of the character comparison
`ScalarPinning.pull_comp` preserves the common lattice identification. The
Galois conditions follow from `ScalarPinning.compatible` and the Weyl group
orders remain units by `ScalarPinning.weyl`.

`LocalLevi.scalarComparison` uses the identity isomorphisms of the extended
groups. `LocalLevi.scalarAlignment` uses the identity of the extended torus and
the given map of separable closures. Its character equation follows from
`ScalarPinning.coordinates_weight` and `ScalarPinning.pull_tower`.
This construction alone makes no claim about primitivity over the new model.
