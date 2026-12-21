# Multiplicity one for the two-block Jacquet functionals

Let `π₀` and `π₁` be smooth representations of `GL_(m+1)(F)` and `GL_(n+1)(F)`, let
`B₀ = Shahidi.twoBlocks (m+1) (n+1)` with blocks `π = twoBlockFactors π₀ π₁`, and let `τ` be the
transposition. The induced models of the `BlockModels` construction and Shahidi's induced
spaces (`ShahidiSourceSpace`, `ShahidiTargetSpace`) are related by the Library's flat transport
to the balanced parameter. This module shows that a Whittaker functional of the `BlockModels`
source induction is a multiple of the transported Shahidi Jacquet functional. It also prepares
the same comparison for the exchanged shape, which `TwoBlockWhittakerTarget` completes.

## Shahidi's target space

The Library's `shahidiTargetSwap` maps Shahidi's target space at `s` for a pair `(π₁, π₂)` to
the source space `I(-s, π₂ ⊗ π₁)` of the exchanged pair. This module constructs its inverse,
precomposition with the rank swap `Shahidi.swapRank`.

- `shahidiTargetInducing_apply` writes the inducing representation of the target induction as
  a scalar times the block tensor action.
- `shahidiUnswapFunction X` is the function `y ↦ X(swapRank y)` attached to a vector `X` of the
  exchanged source induction. It is covariant for the target induction
  (`shahidiUnswapFunction_covariant`) and has an open right stabilizer
  (`shahidiUnswapFunction_stabilizer`).
- `shahidiTargetUnswap` is the resulting linear map back to the target space, with evaluation
  formula `shahidiTargetUnswap_eval`. `shahidiTargetSwapEquiv` packages `shahidiTargetSwap`
  and `shahidiTargetUnswap` as a linear equivalence.

## Multiplicity one

`exists_eq_mul_of_isOfWhittakerType` is a general form of uniqueness of Whittaker functionals.
Let `ρ` on `W` be a representation of `GL_(k+1)` of Whittaker type for a character `θ` of the
upper unipotent group (`RankinSelberg.IsOfWhittakerType`), and let `J` be a nonzero
`θ`-Whittaker functional of `ρ`. Let `Ψ : V ≃ W` be a linear equivalence intertwining an action
`σ` of the upper unipotent group on `V` with `ρ`. Then every functional `ℓ` on `V` with
`ℓ(σ(u) v) = θ(u) ℓ(v)` is `κ · (J ∘ Ψ)` for some scalar `κ`. The proof transports `ℓ` to the
Whittaker functional `ℓ ∘ Ψ⁻¹` of `ρ` and uses that its Whittaker space is one-dimensional.

## The source side

- `extendParameterEquiv_upperUnipotent`: the flat transport `extendParameterEquiv` between
  parameters `s` and `s' = s + c` commutes with the action of upper unipotent elements. On
  them the twisting character `|det|^c` is trivial.
- `balancedSourceChart π₀ π₁ s` is the linear equivalence from the induced model at `s` to
  Shahidi's source space at `s 0 - s 1`. It is the flat transport to the balanced parameter of
  `s 0 - s 1` followed by the Library's balanced source equivalence. The Levi source functional
  `leviSourceFunctional` is the Shahidi Jacquet functional read through this chart
  (`leviSourceFunctional_eq_chart`). The chart commutes with upper unipotent elements
  (`balancedSourceChart_upperUnipotent`).
- `source_eq_mul_leviSourceFunctional`: let Shahidi's source induction at `s 0 - s 1` be of
  Whittaker type, and let the Jacquet functional `J (s 0 - s 1)` be nonzero. Then every
  Whittaker functional `Ω` of the `BlockModels` source induction at `s` satisfies
  `Ω(source f) = κ · leviSourceFunctional J s f` for some `κ` and all `f`. This is
  `exists_eq_mul_of_isOfWhittakerType` applied to `balancedSourceChart`.

## Preparation of the target side

- `entrywiseCharacter_swapRank`: if the rank swap of an upper unipotent element `g` of
  `GL_(b+a+2)` is upper unipotent in `GL_(a+b+2)`, the entrywise character takes the same value
  on the swapped element as the standard character on `g`.
- `balancedTargetChart π₀ π₁ s` is the linear equivalence from the induced model of the
  exchanged shape at `τ s` to Shahidi's source space of the exchanged pair at `-(s 0 - s 1)`.
  It is the flat transport to the permuted balanced parameter, the balanced target equivalence
  and `shahidiTargetSwapEquiv`. The Levi target functional `leviTargetFunctional` is the
  exchanged Jacquet functional read through it (`leviTargetFunctional_eq_chart`). Upper
  unipotent elements act compatibly through the rank swap
  (`balancedTargetChart_upperUnipotent`).
