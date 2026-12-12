# The regular unitary representations of `GL_n(ℂ)` from a principal-series model

Module: `Langlands.Representation.RealReductive.ComplexRegularUnitaryExistence`, namespace
`Langlands.RealReductive.ComplexGroupGK`.

`κ` is strictly decreasing and integral, `wt = baseChangeWeight κ = (-w₀κ, κ)`.

## Results

* `exponent_re_of_mem_regular`: the characters `regularCharacter κ i` (exponent `0`, weight
  `2λ_i` with `λ = -w₀κ + ρ`) have exponents of real part `0`, so they are unitary.
* `regularUnitary_exists_of_model`: if `ComplexUnitaryPrincipalSeriesModelStatement` holds,
  then some `ComplexGroupRepresentation n` has the infinitesimal character of `wt`. The
  hypothesis gives a representation `P` and a linear isomorphism from the `U(n)`-finite
  principal series of the list `regularCharacter κ` onto the `U(n)`-finite vectors of `P`,
  compatible with the Lie algebra actions. `hasInfinitesimalCharacterOfWeight_of_model`
  (module `ComplexRegularUnitaryUniqueness`) then gives the infinitesimal character of `wt`.
  The compatibility with the compact group is not used.
* `complexRegularUnitary_of_model`: the hypothesis `ComplexUnitaryPrincipalSeriesModelStatement`
  implies `ComplexRegularUnitaryStatement n`.
  * Part (1) is `regularUnitary_exists_of_model`.
  * Part (2) is `regularUnitary_unique`.
  * Part (3) is `regularUnitary_twist`.

The hypothesis is the Library statement `ComplexUnitaryPrincipalSeriesModelStatement`. It
says that the unitarily induced principal series has an irreducible unitary Hilbert model.
The module `ComplexRegularUnitaryProof` supplies a proof of it.

## Sources

L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)* (1991), §3.2, (3.3)–(3.5), printed p. 109, describes the representation
of part (1) as unitarily induced from unitary characters of the diagonal torus. Here these
characters are `z ↦ z^{λ_i} z̄^{-λ_i}` with `λ = -w₀κ + ρ`. The infinitesimal character is
computed from the central characters of the principal series
(`ComplexStandardCentralCharacter.envelopingAction_blockEnveloping`), not taken from the
literature.
