# Proper exchange of vanishing cycles with integral and rational ℓ-adic coefficients

Module `Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeProof`. It proves
`Langlands.Henniart.Laumon.VanishingCyclesAdicProperExchangeStatement` (module
`Langlands.Correspondence.Laumon.VanishingCycles`):

    theorem vanishingCyclesAdicProperExchange : VanishingCyclesAdicProperExchangeStatement.{u}

The statement is the proper exchange of the vanishing-cycles triangles on strict charts with
`ℓ`-adic coefficients. Its hypotheses: `ℓ` is a prime different from the characteristic of the
field `k`, the ring `R^nr` of the strict target trait (`endStrictRing k`) is a discrete
valuation ring, the strict charts are locally of finite type and quasi-compact over `R^nr`,
`a` is a proper morphism of strict charts with `φ.total = a` for a morphism `φ` of their
nearby-cycles models, and the special-fibre and generic squares are cartesian. The page of
`Langlands.Correspondence.Laumon.VanishingCycles` states it in full and relates it to SGA 7 XIII.
It has three parts:

1. at every derived complete bounded constructible complex `K` with coefficients in the ring of
   integers `𝒪_L` of a finite extension `L` of `ℚ_ℓ` in `ℚ̄_ℓ`, there is a morphism of triangles
   from the vanishing-cycles triangle of `Ra_* K` to `Ra'_*` of that of `K`, whose first component
   is the base change map and whose second is the pushforward exchange of nearby cycles, with all
   three components invertible;
2. the same at every bounded constructible complex with `ℚ̄_ℓ`-coefficients;
3. for systems `S₁`, `S₂` of maps on the vanishing cycles of the two charts, every proper
   exchange of triangles at a derived complete bounded constructible `𝒪_L`-complex `K` has
   corresponding proper exchanges (third components matched through the coefficient
   comparisons) at the reductions of `K` modulo `ℓⁿ` for every `n`, at `L ⊗ K` and at
   `ℚ̄_ℓ ⊗ K`, the last with all three components invertible.

## Proof

The theorem applies two results proved in other modules:

- `vanishingCyclesAdicProperExchangeReduction`
  (module `Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeReduction`), a proof
  of `VanishingCyclesAdicProperExchangeReductionStatement`: the proper exchange for every
  commutative condensed coefficient ring, `VanishingCyclesProperExchangeStatement`, implies
  `VanishingCyclesAdicProperExchangeStatement`;
- `vanishingCyclesProperExchange`
  (module `Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeProof`), a proof of
  `VanishingCyclesProperExchangeStatement`.

The page of `Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeReduction`
describes how the three parts follow from the proper exchange with arbitrary coefficients: proper
base change for derived complete complexes and integral models of `ℚ̄_ℓ`-complexes from
weil-conjectures make the base change map and the pushforward exchange invertible, and the
compatibility of the proper exchange with a change of coefficients gives the reductions and the
rationalizations.
