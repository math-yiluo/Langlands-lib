# Lowest `U(n)`-type vectors of arbitrary complex principal series

Module: `Langlands.Representation.Archimedean.LowestKTypePerm`, namespace
`Langlands.Archimedean.LowestKType`.

Notation as in `LowestKTypeVector`. `P_σ = permUnitary σ` is the permutation matrix of `σ`,
as an element of `U(n)`. `ComplexPermutation.permKMap d σ` is the Library's `U(n)`-equivariant
injective linear map from `SF n (List.ofFn d)` to `SF n (List.ofFn (d ∘ σ⁻¹))`.

## Results

For `(𝔤𝔩_n(ℂ), U(n))`-modules `(ρ₁, π₁)` and `(ρ₂, π₂)` (`IsComplexGKModule`) and a linear map
`Ψ` with `Ψ ∘ ρ₁(k) = ρ₂(k) ∘ Ψ` for all `k ∈ U(n)`:

* `map_lie_of_equivariant`: `Ψ ∘ π₁(1 ⊗ Y) = π₂(1 ⊗ Y) ∘ Ψ` for skew-Hermitian `Y`.
* `map_complexCompactAction_of_equivariant`:
  `Ψ ∘ complexCompactAction π₁ Z = complexCompactAction π₂ Z ∘ Ψ` for every complex `Z`.
* `isHighestWeightVector_map`: if `Ψ` is moreover injective, it maps highest weight vectors of
  weight `μ` for `complexCompactAction π₁` to highest weight vectors of weight `μ` for
  `complexCompactAction π₂`.

For standard modules:

* `permKMap_apply_unitary`: `(permKMap d σ f)(κ) = f(P_σ κ)` for `κ ∈ U(n)`.
* `complexStandardRep_permKMap`: `permKMap d σ` is `U(n)`-equivariant (the Library's
  `permKMap_equivariant`).
* `exists_lowestVector`: let `b : Fin n → ComplexCharacterData` and `σ` be a permutation with
  `(b (σ i)).weight = minorWeight c e i` for all `i`. Then some `f ∈ SF n (List.ofFn b)` has
  `f(κ) = M(P_σ κ)` for `κ ∈ U(n)`, and `f` is a highest weight vector of weight
  `p ↦ rightWt c e p` for `complexCompactAction`.

## Proof

* `map_lie_of_equivariant`: it suffices to test against every linear functional `ℓ`. The
  `(𝔤, K)`-module axiom (`hasDerivAt_skewExp`) computes
  `ℓ(Ψ(π₁(1 ⊗ Y) v))` as the derivative at `0` of `t ↦ ℓ(Ψ(ρ₁(exp tY) v))`. It computes
  `ℓ(π₂(1 ⊗ Y) Ψ v)` as the derivative of `t ↦ ℓ(ρ₂(exp tY) Ψ v)`, and the two curves agree by
  equivariance.
* `map_complexCompactAction_of_equivariant` applies this to `skewPart Z` and `imPart Z`.
* `permKMap_apply_unitary` unfolds `permKMap` through the Library's `frobeniusFunction_eq` at
  `κ`, with trivial Borel factor.
* `exists_lowestVector`: put `d = b ∘ σ`, whose weights are the minor weights. Take the sorted
  vector `f₀ ∈ SF n (List.ofFn d)` of `exists_minorMonomial_vector`; it is a highest weight
  vector by `isHighestWeightVector_minorVector`. Then `permKMap d σ f₀` lies in the standard
  module of `d ∘ σ⁻¹ = b`. Its values on `U(n)` are `M(P_σ κ)`, and it is a highest weight vector
  by `isHighestWeightVector_map`. The identification of `List.ofFn (d ∘ σ⁻¹)` with
  `List.ofFn b` is done by generalizing the list and substituting the equality.

## Provenance

The `U(n)`-types and their highest weights follow D. A. Vogan, Jr., *The unitary dual of GL(n)
over an archimedean field*, Invent. Math. 83 (1986), 449–505, (5.2)–(5.4), p. 459. That a
`K`-equivariant map commutes with the differentiated action of `𝔨` is the definition of a
`(𝔤, K)`-module. The rearrangement of the characters is the Library's `permKMap`. No literature
statement is claimed for the results of this module.
