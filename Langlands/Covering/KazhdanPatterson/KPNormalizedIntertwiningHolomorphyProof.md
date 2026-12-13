# Holomorphy of the L-normalized Kazhdan–Patterson intertwining integrals

Module `Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningHolomorphyProof`.

## Results

- `kpNormalizedIntertwiningHolomorphyKFinite` proves
  `KPNormalizedIntertwiningHolomorphyKFiniteStatement` for inducing sections whose translates
  by the preimage of the archimedean compact subgroup span a finite-dimensional space.
- `kpNormalizedIntertwiningHolomorphyProperties_of_coefficientProperties` shows that for a cover given by
  `D` with the lift `σ` of the rational points, `KPNormalizedIntertwiningCoefficientProperties`
  implies `KPNormalizedIntertwiningHolomorphyProperties`.
- `kpNormalizedIntertwiningHolomorphyStatement_of_coefficientStatement` shows that
  `KPNormalizedIntertwiningCoefficientStatement` implies
  `KPNormalizedIntertwiningHolomorphyStatement`. Both statements quantify over the same Kazhdan–Patterson
  covers, so this is the previous result applied cover by cover.
- `isOpen_kpCoefficientStrip` shows that the strip
  `{ν | n((λ_m + Re ν_m) - (λ_k + Re ν_k)) < 1 for all k < m}`, i.e. `n⟨λ + Re ν, β⟩ > -1` for every
  positive root `β`, is open.

The only arithmetic input beyond `KPNormalizedIntertwiningCoefficientProperties` is the functional
equation of Hecke and Tate, which Kazhdan–Patterson, *Metaplectic forms* (1984), §II.1
(pp. 111–112) also use alongside their normalized operators. It turns the factors
`Λ'_α(1 - z_α)` of the inverse root characters into the factors `Λ_α(z_α)` of the root characters.

## Proof

The theorem `kpNormalizedIntertwiningCoefficient` supplies the coefficient identity for every
inducing section. For a compact-finite section, we use its membership in `kpEisensteinSections`
and apply the following argument without changing the section or the given continuation.
The output is a scalar holomorphic function for each evaluation point, with the same
neighbourhood for all evaluation points.

Let `μ, ω, λ, χ, Λ, w, f, M, DM` and `ν₀` be as in `KPNormalizedIntertwiningHolomorphyProperties`,
with `λ + Re ν₀` in the closed dominant chamber.

1. For each pair `i < j`, `HeckeCharacter.IsCompletedLFunction.exists_inv_one_sub` with
   `τ = -1 - n(λ_i - λ_j)` gives a completed L-function `Λ'_{ij}` of `χ_{ij}⁻¹` and an entire
   `e_{ij}`. At every `z` with `τ < Re z` where `Λ_{ij}` is holomorphic, `Λ'_{ij}` is holomorphic
   at `1 - z` and `Λ'_{ij}(1 - z) = e_{ij}(z) Λ_{ij}(z)`.
2. The neighbourhood `W` is the strip above. It is open by `isOpen_kpCoefficientStrip`. It
   contains `ν₀`, because `λ_m + Re ν₀_m ≤ λ_k + Re ν₀_k` for `k < m` makes the left side
   `≤ 0 < 1`.
3. For fixed `g`, `KPNormalizedIntertwiningCoefficientProperties` applied with the `Λ'_{ij}`
   gives `h` holomorphic on the strip. At every `ν ∈ DM` in the strip at which `Λ_α` is holomorphic
   at `1 + z_α(ν)` and `Λ'_α` at `1 - z_α(ν)` (`α ∈ N(w)`), it gives
   `(∏_{α ∈ N(w)} Λ_α(1 + z_α(ν))) M ν g = (∏_{α ∈ N(w)} Λ'_α(1 - z_α(ν))) h ν`.
4. The holomorphic function of the conclusion is `ν ↦ (∏_{α ∈ N(w)} e_α(z_α(ν))) h ν`.
   Its first factor is a finite product of entire functions of the linear forms
   `z_α(ν) = n(ν_i - ν_j)`. Its differentiability comes from `HasFDerivAt.finsetProd`.
5. Let `ν ∈ W ∩ DM` with `Λ_α` holomorphic at `z_α(ν)` and at `1 + z_α(ν)` for `α = (i, j) ∈ N(w)`.
   In the strip `Re z_α(ν) = n(Re ν_i - Re ν_j) > -1 - n(λ_i - λ_j)`, so step 1 applies at
   `z_α(ν)`. It gives the holomorphy of `Λ'_α` at `1 - z_α(ν)` needed in step 3, and
   `Λ'_α(1 - z_α(ν)) = e_α(z_α(ν)) Λ_α(z_α(ν))`. Substituting and splitting the product
   (`Finset.prod_mul_distrib`) gives the identity of `KPNormalizedIntertwiningHolomorphyProperties`.
