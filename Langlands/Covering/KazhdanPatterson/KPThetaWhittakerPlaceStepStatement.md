# Removing one place from a coefficient function

The module `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceStepStatement` states the
one-place step of the compatibility of the coefficient functions `c_S` of Kazhdan and Patterson,
*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2, p. 119, in the corrected form of their
*Corrections to: Metaplectic forms*, Publ. Math. IHÉS 62 (1985), p. 419: passing from a set `S`
of places to `S ∪ {v}` multiplies the coefficient function by the local factor `T_v`. The file
states the property and does not prove it.

## Sources

- Kazhdan–Patterson, *Metaplectic forms*. §II.2, p. 119 (PDF p. 86): the space `V(S)`, the
  vectors `v_{0,v}`, the coefficient functions `c_S` and the relations `(*)`; the claimed equality
  `c_S = c_{S'}` on `H̃_𝔸(S)`. §I.4, pp. 85–87: Theorem I.4.2, the value of the Whittaker
  functional `Λ(c)` on the translates of the spherical vector, for `c` satisfying the relations
  `(*)`. §I.2, p. 63: Proposition I.2.4, the image of the spherical vector under the intertwining
  operators.
- Kazhdan–Patterson, *Corrections to: Metaplectic forms*, p. 419: the assertion
  `⟨λ_{η_v}, v_{0,v}⟩ = 0` for `η_v ∉ H̃_{*,v}` used on p. 119 is false; the corrected relation
  `∑_{η_v ∈ H̃_{*,v} \ H̃_v} c_{S ∪ {v}}(η × η_v) ⟨λ_{η_v}, v_{0,v}⟩ = c_S(η)`, the evaluation of
  the left side as `c_{S ∪ {v}}(η × 1) (1 − q_v⁻¹)(1 − q_v⁻²) ⋯ (1 − q_v^{-r}) / (1 − q_v⁻¹)^r`
  by Theorem I.4.2 and Proposition I.2.4, and the factor `T(S)`.

## Notation

The notation is that of `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerFiniteExpansion`:
`H̃_𝔸(S) = kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S`, coefficient functions at `S` are the
functions with `IsKPThetaWhittakerCoefficientAt … S`, and `T_v = kpWhittakerCorrection r {v}` is
`(1 + q_v⁻¹)(1 + q_v⁻¹ + q_v⁻²) ⋯ (1 + q_v⁻¹ + ⋯ + q_v^{-(r-1)})` for a finite place `v` with
residue field of order `q_v`, and `1` for an archimedean place. Since
`(1 − q_v^{-(k+1)}) / (1 − q_v⁻¹) = 1 + q_v⁻¹ + ⋯ + q_v^{-k}`, `T_v` is the factor of the
Corrections.

## `KPThetaWhittakerPlaceStepProperties`

The data and hypotheses are those of `KPThetaWhittakerCompatibilityProperties` (the data of
`KPThetaWhittakerProperties`: an exceptional quasicharacter `ω` with exponent `l`, root characters
and their completed L-functions, the continued Eisenstein series `Eis` with a residue `θ`, the
family `H`, the character `ω'` of `H̃_{*,𝔸}` and the character `ψ`). The property asserts a finite
set `S₀` of places such that for every finite `S ⊇ S₀`, every place `v ∉ S` and every coefficient
function `c'` at `S ∪ {v}`, the function

`η ↦ T_v c'(η)` for `η ∈ H̃_𝔸(S)`, and `η ↦ 0` otherwise

(`Set.indicator` of `H̃_𝔸(S)`) is a coefficient function at `S`. The set `S ∪ {v}` is
`insert v S`, formed with classical decidable equality of places.

The form asserts no existence: it holds trivially at `S ∪ {v}` when there is no coefficient
function there. Two of the three clauses of a coefficient function at `S` follow from those at
`S ∪ {v}` without further mathematics: the function vanishes off `H̃_𝔸(S)` by construction, and
the transformation law under `H̃_{*,𝔸}(S) ⊆ H̃_{*,𝔸}(S ∪ {v})` is inherited because
`H̃_𝔸(S) ⊆ H̃_𝔸(S ∪ {v})` and `H̃_𝔸(S)` is stable under `H̃_{*,𝔸}(S)`. The content is the third
clause, the finite expansion at `S` with the coefficients `T_v c'`.

`KPThetaWhittakerPlaceStepStatement` asserts the property on the number field cover of
`KPThetaWhittakerStatement`, with the data and quantifiers of
`KPThetaWhittakerCompatibilityStatement`.

## Why the property is expected to hold

This is the argument of the Corrections, not a proof in this file. Take `S₀` so large that for
`v ∉ S₀`: `|n|_v = 1`, `ψ_v` has conductor `𝒪_v`, `ω'_v` is trivial on `H̃_{*,v} ∩ K_v^*`, `H v`
contains `H̃_v ∩ K_v^*`, and the global form of the separation of Lemma I.3.1 (p. 74) holds at
every `S ⊇ S₀`, so that the expansion determines a coefficient function on `H̃_𝔸(S)`.
Let `f₀` and `f` be as in the expansion at `S`, with `f` a pure tensor spherical outside `S`.

1. `f` is also spherical outside `S ∪ {v}`, since `D.liftedLevelAway (S ∪ {v})` is contained in
   `D.liftedLevelAway S`, so the expansion at `S ∪ {v}` applies to `f`.
2. The Jacquet integral `Λ_{S ∪ {v}}(η × η_v, f)` splits off the local integral
   `⟨λ_{η_v}, v_{0,v}⟩` over `N(K_v)`, for the Haar measure on `K_v` with `meas(𝒪_v) = 1` coming
   from the decomposition of `μ`; on `H̃_𝔸(S)` the integral `Λ_S` has the local factor `1` at `v`.
   The exceptional `ω` is dominant (p. 71), so the local integrals converge.
3. The functional `f ↦ W(θ(f₀))` factors through the long intertwining operator, so the
   coefficients `c'` satisfy the relations `(*)` at `v` (pp. 76 and 119), the hypotheses of
   Theorem I.4.2.
4. Theorem I.4.2 at `h = 1` and Proposition I.2.4 give
   `∑_{η_v} c'(η × η_v) ⟨λ_{η_v}, v_{0,v}⟩ = T_v c'(η × 1) = T_v c'(η)`, the last equality by
   the transformation law, since `ω'_v δ_B^{1/2}` is trivial on `H̃_{*,v} ∩ K_v^*`.

Summing over the cosets of `H̃_{*,𝔸}(S) \ H̃_𝔸(S)` turns the expansion at `S ∪ {v}` into the
expansion at `S` with coefficients `T_v c'`.

## Use

Together with the separation of the Jacquet integrals, the property gives the compatibility
`KPThetaWhittakerCompatibilityProperties`: iterating it over the places of `S' \ S` shows that
`T(S' \ S) c_{S'}`, restricted to `H̃_𝔸(S)`, is a coefficient function at `S`; by the separation
it equals `c_S` on `H̃_𝔸(S)`, and `T(S') = T(S) T(S' \ S)`.
