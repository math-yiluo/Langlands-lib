# The local-coefficient equation as a relation of Whittaker functionals

Let `π₀`, `π₁` be representations of `GL_(m+1)(F)` and `GL_(n+1)(F)` with central characters
`ω₀`, `ω₁`, Whittaker functionals `ℓ₀`, `ℓ₁` and the blocks `π = twoBlockFactors π₀ π₁`. On
the balanced parameter line `balancedTwoBlockParameter z = (z/2, -z/2)`, this module turns
Shahidi's local-coefficient equation (0.3) with Levi-stabilized Jacquet integrals into a
relation between two Whittaker functionals:

- `J`, a Whittaker functional of Shahidi's source induction `I(z, π₀ ⊗ π₁)` that agrees with
  the Jacquet integral of `pairFunctional ℓ₀ ℓ₁` on cell vectors;
- `J'`, a Whittaker functional of the source induction `I(-z, π₁ ⊗ π₀)` of the exchanged
  pair that agrees with the Jacquet integral of `pairFunctional ℓ₁ ℓ₀` on cell vectors.

## Results

- `hasActionStableIntegral_swapped_of_smul_pairFlip_symm`: rescaling a function by `k ≠ 0`
  and flipping its tensor factors inside a Levi-stabilized swapped Jacquet integral. If the
  integrand of `g ↦ k • pairFlip⁻¹ (B g)` for `ℓ₁ ⊗ ℓ₂` has stable value `w`, then the
  integrand of `B` for `ℓ₂ ⊗ ℓ₁` has stable value `k⁻¹ w`.
- `twoBlockEval_shahidiTargetSwap`: the evaluation of the transported target vector
  `shahidiTargetSwap X` (module `Shahidi/TargetSwapTransport`) is the evaluation of `X` at
  the rank-swapped argument.
- `shahidiLeviJacquet_eq_of_cell` and `shahidiLeviSwappedJacquet_eq_of_cell`: the
  statements of `leviJacquet_eq_of_cell` and `leviSwappedJacquet_eq_of_cell` (module
  `CocycleLeviJacquetValue`) for Shahidi's source and target inductions.
- `balancedLeviCoefficient_relation`: let `ν` be a σ-finite additive Haar measure, `A` the
  convergent signed intertwiner at the balanced parameter of `z` for `ν`, and `f` a vector
  of the two-block induction. Suppose the Shahidi section of `f` satisfies the
  Levi-stabilized equation (0.3) with the constant `c`. That is, its intertwining integral
  `A''` for `rectangularMeasure ν (n + 1) (m + 1)` exists, its Jacquet integral stabilizes
  to `w`, the swapped Jacquet integral of `A''` stabilizes to `w'`, and `w' = c⁻¹ w` (the
  form of `SatisfiesLeviLocalCoefficientEquation`, module `Shahidi/LeviLocalCoefficient`).
  Then
  `ω₀(-1)^(-(n+1)) J'(A f) = c⁻¹ J(f)`,
  with `A f` read in the source induction of the exchanged pair.

## Proof of the relation

By `shahidiLeviJacquet_eq_of_cell`, `w = J(f)`. By `signedIntertwiningIntegral_to_shahidi`
(module `CocycleShahidiIntegral`), `A''` is `ω₀(-1)^(-(n+1)) pairFlip⁻¹` applied to the
target section of `A f`. The rescaling lemma and `shahidiLeviSwappedJacquet_eq_of_cell`
identify `w'` with `ω₀(-1)^(-(n+1)) J'(A f)`.

## Source

F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
GL(n)*, Amer. J. Math. 106 (1984), printed page 72: the intertwining integral (0.1), the
Whittaker functional (0.2), and the relation (0.3) `λ^(-s)(A(s) f) = C_χ(s, π)⁻¹ λ^s(f)`.
