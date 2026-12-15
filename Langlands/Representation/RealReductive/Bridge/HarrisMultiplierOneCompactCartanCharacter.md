# The compact Cartan character formula on the multiplier-one Harris group

`Langlands.RealReductive.Bridge.harrisMultiplierOneCompactCartanCharacter`
proves `HarrisMultiplierOneCompactCartanCharacterStatement D C`. The formula
uses the positive roots determined by the parameter, as in Harish-Chandra,
*Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966), §41,
Theorem 16, p. 96. The group here is the multiplier kernel `H = ker ν`.

The proof applies `harrisIdentityComponentCompactCartanReduction` from
`Bridge.HarrisIdentityComponentCompactCartanReduction`. Its key group
identification is that the zero group of the identity component `R°` of
`harrisSimilitude D C` is isomorphic to `H`. This gives the connected zero
group needed for the character formula even when the full similitude group
has elements of negative multiplier.

The first input is `discreteSeriesCompactCartanCharacter` from
`Langlands.Representation.RealReductive.DiscreteSeriesCompactCartanCharacterProof`,
applied to `R°`. The finite-dimensionality instance over the rationals
comes from `D.finite_rat`. The algebra and group of `R°` both have universe
`w`, while the Hilbert space has universe `h`. The theorem supplies a single
parameter for the character formula and the infinitesimal character on
the restricted Harish-Chandra module.

The second input combines three results from the `Bridge` modules under
`Langlands.Representation.RealReductive`.

1. `harrisIdentityComponentTransfer` in `HarrisIdentityComponentTransfer`
   gives the irreducible discrete series of `R°` on the closure of the
   summand and transports its regular character function to `H`.
2. `harrisIdentityComponentTorusFormula` in `HarrisIdentityComponentTorusFormula`
   supplies the diagonal compact Cartan and converts the parameter into
   weights `lam` with distinct entries in each block and integral `lam - ρ`,
   where `ρ c = (n - 1)/2 - c`. It expresses the formula in diagonal
   coordinates with the signature Weyl subgroup and sign `(-1)^(n-1)`.
3. `harrisIdentityComponentInfinitesimalCharacter` in
   `HarrisIdentityComponentInfinitesimalCharacter` computes the action of
   the Gelfand central elements on the summand from those same weights.
   The lower Verma weight in each block is `lam τ + ρ`.

The reduction concludes by applying `harrisMultiplierOneCompactCartanCharacterReduction`
from `Bridge.HarrisMultiplierOneCompactCartanCharacterReduction`. Separation
by the Gelfand central elements identifies `lam τ` up to permutation with
the prescribed weight `ν τ - ρ`. Uniqueness on the regular set gives the
formula for every regular character function of the summand.
