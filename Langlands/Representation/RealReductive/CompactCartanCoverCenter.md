# Infinitesimal characters through a compact Cartan cover

The covering argument of Knapp (1986), Theorem 9.20, printed pp. 310–311,
motivates comparing a model's central character with that of its descent.
`inverseCenterEquiv` restricts the enveloping algebra equivalence induced by
the inverse complexified differential to the two centers. In `lift_center`,
agreement on Lie algebra generators shows that composing a Lie action with
this differential has the expected effect on the action of central elements.
`scalar_descend` applies this equality to the descended Lie action.

For a regular form on a compact Cartan, `parameter_center_descend` verifies
the parameter condition for the character obtained by precomposition with
`inverseCenterEquiv`. The existence theorem for a compact Cartan parameter
provides ellipticity and positivity for the restricted system downstairs.
For the witness, use the same nonzero vector as upstairs and compose its Lie
action with the inverse complexified differential. Restriction to the compact
part of either Cartan is reversible because the Cartan is compact. This reduces
the annihilation equations to transport of root spaces and the weight equation
to the image formula for the half sum. The Lie split component downstairs is
zero. Finally `lift_center` gives the central eigenvalue equation on the witness.
