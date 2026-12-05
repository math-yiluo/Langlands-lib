# Galois equivariance of the finite Fourier stalk restriction at a point

Module `Langlands.Correspondence.Laumon.FourierFiniteCyclesStalkEquivariance`, namespace
`Langlands.Henniart.Laumon`. It imports `FourierFiniteCyclesReductionStatement` and
`PointStalkRestriction` (both in `Langlands.Correspondence.Laumon`) and the tactic modules
`Langlands.Tactic.ExactModProofsReducible` and `Langlands.Tactic.KernelApplication`.

## Notation

`k` is a finite field, `ℓ` a prime different from its characteristic, `Λ` the condensed ring
`Profinite.padicAlgClRingObj ℓ`, `κ` a field over `k` and `a : κ`. `π` is the arithmetic finite
chart `fourierTraitProjection p b` over the henselian trait `S_a` and `f₀` the identity chart of
`S_a`. `σ` is an element of the arithmetic Galois group `Gal(endGenericClosure κ / endField κ)`,
and `s_σ` denotes the induced automorphism `strictChartSpecialGalois` of the special fibre of a
strict chart. `x₁ = (∞, s̄)` is `finiteFourierInfinityStrictPoint k a`, `x₂ = s̄` is
`finiteFourierTargetPoint κ`, and `c_s = finiteFourierChartSpecialMap k a` is the map of special
fibres. `S` and `T` are vanishing-cycles maps (`VanishingCyclesMaps`) on `π` and on `f₀`, `K` a
bounded constructible complex on the source line, `B` its chart kernel and `t` a third component
(`FiniteFourierExchangeThird ℓ ψ a K`).

## Statements

- `finiteFourierInfinityStrictPoint_galois`. `x₁ ≫ s_σ = Spec(strictResidueGalois σ) ≫ x₁` on the
  special fibre of the finite chart.
- `finiteFourierTargetPoint_galois`. `x₂ ≫ s_σ = Spec(strictResidueGalois σ) ≫ x₂` on the special
  fibre of the identity chart.
- `finiteFourierChartSpecial_galoisSquare`. The square formed by `s_σ` on the two special fibres
  and `c_s` on both sides commutes.
- `finiteFourierStalkRestriction_intertwines`. Suppose that the map
  `m = T.map (finiteFourierTargetComparison ℓ ψ a K) ≫ t` into `R(c_s)_* RΦ(B)` intertwines the
  actions of `σ` through the base change map of the Galois square: `L(s_σ)^* m`, followed by
  that base change map and `R(c_s)_*` of the action `S.act` of `σ` on `RΦ(B)`, equals `T.act`
  followed by `m`. Then the map induced on stalk complexes (`pointComplexMap`) by
  `finiteFourierStalkRestriction ℓ T ψ a K t` intertwines the actions `rationalPointStalkAction`
  of `σ` on the stalk of `RΦ(B)` at `x₁` and on the stalk of `RΦ_{η̄}(K')` at `x₂`.

## Proofs

`finiteFourierInfinityStrictPoint_galois` and `finiteFourierTargetPoint_galois`.
`rationalStrictChartPoint_galois` (module `NearbyCycles`) for the rational points
`finiteFourierInfinityPoint k a` and the closed point of `S_a`.

`finiteFourierChartSpecial_galoisSquare`. `strictChartSpecialGaloisSquare` (module
`VanishingCyclesNaturalProperExchange`) for the chart map of `π` over `f₀`.

`finiteFourierStalkRestriction_intertwines`. `pointStalkRestriction_intertwines` (module
`PointStalkRestriction`) applied to the two points, the map `c_s`, the three Galois statements
above and the map `m`. The hypothesis of that lemma is taken with the domain written as it
stands (tactic `note_dom` of `Langlands.Tactic.KernelApplication`), and the given hypothesis is
converted to it by `exact_mod_proofs_defeq`: the two propositions differ only in proofs. The
conclusion is then converted to the goal by `exact_conv`, an implication checked by the kernel.
These steps avoid a unification of the large types of the derived categories by the
elaborator.
