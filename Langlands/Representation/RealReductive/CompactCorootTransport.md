# Simultaneous coroot evaluation after changing Cartans

The comparison of exponents for translation in Knapp, *Representation Theory of Semisimple Groups* (1986), printed pp. 434–436 and 462, requires two properties of transported parameters. The seed has a free Weyl orbit, and a negative seed value on a coroot forces a nonpositive target value there. This module derives those properties for imaginary parameters on a compact Cartan, assuming regularity for the first assertion and common dominance for the second.

## Normalization

`IsCompactCorootTransport` requires that evaluation at each normalized coroot on the destination Cartan be evaluation at one compact coroot for **all** source parameters. On the compact Cartan itself, restrict the root of a normalized bracket to the real Cartan. The two opposite root spaces are one-dimensional. The bracket representation of the compact coroot vector from `CompactCartanRhoDominance` therefore differs from the given normalized bracket by a scalar. Evaluating the root on both sides identifies the scalar and gives exactly `compactCartanCorootElement`.

## Changes of Cartan

A Lie algebra equivalence carrying one Cartan to another transports normalized brackets. Consequently the evaluation property survives pullback, including the switch to exponential chart coordinates and the action of any Weyl element. The proof of `exists_cartanWeightTransport_with_coroots` uses the split dimension induction of `CartanRealRootDescent`. It keeps this extra property at compact conjugation and each inverse Cayley step, for the same transport that carries central characters and tensor weights.

## Consequences

The evaluation of an imaginary compact parameter at the normalized coroot is the real root pairing times a strictly positive factor. Regularity makes every such value nonzero. `IsRealCorootRegular.injective` then proves injectivity of the Weyl orbit map in slice coordinates.

For two imaginary parameters dominant for the same system, evaluate both on the same compact coroot after a common Weyl action. If the first value is negative, the corresponding compact root cannot be positive. Its negative is positive, so dominance gives a nonpositive second value. This comparison concerns coroot directions only.
