# Ranks of the reflected Tate twist

Module `Langlands.Correspondence.Laumon.ReflectionTwistRank`. It proves
`ReflectionTwistRankStatement` (module `Langlands.Correspondence.Laumon.FourierRankComparisons`)
as the theorem `reflectionTwistRank`.

## Statement

Let `k` be a finite field, `ℓ ≠ char k` a prime and `A = fourierLine k` the affine line over `k`.
For a bounded constructible complex `K` on `A`, let

`T = (-1)^*K ⊗ ℚ̄_ℓ(-1)`,

where `-1 = fourierNegation k` is the reflection `x ↦ -x`, `(-1)^*` is
`boundedConstructibleUpperStar`, and `ℚ̄_ℓ(-1)` is `boundedConstructibleTateTwist ℓ A (-1) 0`.
Then

* the generic ranks agree: `r(T) = r(K)` (`genericRank`);
* for closed points `x`, `y` of `A` (elements of `finitePoints`) with `y = -x`, the stalk ranks
  agree: `r_x(T) = r_y(K)` (`stalkRank`).

Source: G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), (1.2.2.1), p. 141, and the proof of
Proposition (2.3.1.1), pp. 158–159, where the inverse formulas are deduced from the involutivity
`FTψ(FTψ(K)) ≅ (-1)^*K(-1)` of (1.3.2.3). The Tate twist is lisse of rank one and the reflection
is an automorphism of `A` over `k`, so neither changes the ranks.

## Proof

The characteristic of the finite field `k` is prime (`CharP.char_is_prime`). The reflection is an
isomorphism of schemes (the instance `IsIso (affineLine.neg k)` of weil-conjectures).

* Generic rank: `genericRank_tensor_tateTwist` (module `CohomologySheafTensorFlat`) gives
  `r(T) = r((-1)^*K)`, and `genericRank_upperStar_of_isIso` (module `GenericRankUpperStarIso`)
  gives `r((-1)^*K) = r(K)`.
* Stalk ranks: `stalkRank_tensor_tateTwist` (module `CohomologySheafTensorFlat`) gives
  `r_x(T) = r_x((-1)^*K)`. Termwise in the finite sum defining `stalkRank`,
  `stalkDimension_upperStar` (module `StalkDimensionBaseChange`) gives
  `dim 𝓗ⁱ((-1)^*K)_x̄ = dim 𝓗ⁱ(K)_ȳ`, since the reflection maps `x` to `y`.

The axioms of `reflectionTwistRank` are `propext`, `Classical.choice` and `Quot.sound`.
