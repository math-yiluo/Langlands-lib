# Rational proper exchange on strict charts

Module `Langlands.Correspondence.Laumon.FourierFiniteCyclesExchangeIso`, namespace
`Langlands.Henniart.Laumon`. It imports
`Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeComponents`.

## Notation

`ℓ` is a prime and `Λ = Profinite.padicAlgClRingObj ℓ` the condensed ring of `ℚ̄_ℓ`. `k` is a
field whose strict henselian ring `endStrictRing k` is a discrete valuation ring. `f₁ : X₁ ⟶
Spec A₁` and `f₂ : X₂ ⟶ Spec A₂` are arithmetic charts over the strict target through
`ι₁ : A₁ → R^nr`, `ι₂ : A₂ → R^nr`. Their strict chart structure maps are locally of finite type
and quasi-compact. `a` is a proper morphism of the strict charts, `a'` a morphism of the special
fibres and `φ` a morphism of the nearby-cycles models over `a`, `a'` with `φ.total = a`. `sq`
is the special-fibre square, assumed Cartesian (`hi`). The square of geometric generic fibres
`hε` is also assumed Cartesian. `B` is a bounded constructible complex on the strict chart of
`f₁`.

## Statements

- `isIso_hom₃_of_isVanishingCyclesProperExchange_padicAlgCl`. If `θ` is a proper exchange of the
  vanishing-cycles triangles at `B` (`IsVanishingCyclesProperExchange Λ φ sq B θ`: first
  component the base change map of `sq`, second component the pushforward exchange of nearby
  cycles of `φ`), then its third component `θ.hom₃ : Φ₂(Ra_* B) ⟶ Ra'_* Φ₁(B)` is an isomorphism.
- `isIso_of_exists_isVanishingCyclesProperExchange_padicAlgCl`. A map `t` that is the third
  component of some proper exchange of triangles at `B` is an isomorphism.

These are the rational form of the proper base change for vanishing cycles, SGA 7 XIII
(2.1.7.1): for a proper map of models, the exchange of vanishing cycles is an isomorphism.

## Proofs

`isIso_hom₃_of_isVanishingCyclesProperExchange_padicAlgCl`. The special square in `θ`'s predicate
is replaced by `hi.toCommSq`, using that commutative squares are propositions. `isIso_properExchange_components_padicAlgCl` (module
`VanishingCyclesAdicProperExchangeComponents`) gives the invertibility of the base change map and
of the pushforward exchange of nearby cycles at `B`. `isIso_of_isVanishingCyclesProperExchange`
(module `VanishingCyclesProperExchangeConsequences`) then makes all three components of `θ`
invertible. A small local tactic checks the final application in an auxiliary theorem.

`isIso_of_exists_isVanishingCyclesProperExchange_padicAlgCl`. Destructure the witness and apply
the first statement.
