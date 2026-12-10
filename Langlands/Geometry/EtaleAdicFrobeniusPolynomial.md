# Integer polynomials in an automorphism pullback on finite-level `ℓ`-adic cohomology

The module `Langlands.Geometry.EtaleAdicFrobeniusPolynomial` shows that an
integer polynomial killing the pullback along an automorphism on
weil-conjectures' pro-étale cohomology `Hⁱ(S, ℚ̄_ℓ)` kills the same pullback
on every finite-level group `Hⁱ(S, ℤ/ℓᵐ)`, up to one power of `ℓ`
independent of `m`. The module is internal and asserts no result from the
literature. It is a step towards the purity of the cohomology with constant
coefficients of a smooth proper scheme over a finite field (Deligne,
*La conjecture de Weil. II*, Corollaire 3.3.9): there the automorphism is
the geometric Galois Frobenius of the geometric fibre, and the polynomial
has Weil numbers as roots.

Notation: `ℓ` is a prime, `S` a scheme, `g : S ≅ S` an automorphism. From
weil-conjectures (namespace `AlgebraicGeometry.ProEtale`):
`IntegralAdicH S ℓ i = Hⁱ(S, ℤ_ℓ)`, `FiniteAdicH S ℓ m i = Hⁱ(S, ℤ/ℓᵐ)` (as
`ℤ_ℓ`-modules) and `AdicConstantH ℓ S i = Hⁱ(S, ℚ̄_ℓ)` (a `ℚ̄_ℓ`-vector
space) are pro-étale cohomology groups; `integralAdicHPullback g`,
`finiteAdicHPullback g` and `adicConstantHPullback ℓ g` are the pullbacks
`g^*` on them; `reduction S ℓ m i : Hⁱ(S, ℤ_ℓ) ⟶ Hⁱ(S, ℤ/ℓᵐ)` is the
reduction and `integralToAdicConstantH ℓ S i : Hⁱ(S, ℤ_ℓ) ⟶ Hⁱ(S, ℚ̄_ℓ)` the
map induced by `ℤ_ℓ ⊆ ℚ̄_ℓ`. For an integer polynomial `R` and an
endomorphism `a`, `R(a) = aeval a R`. All declarations are in the namespace
`Langlands.Geometry.EtaleAdicFrobeniusPolynomial`.

## Intertwining

- `integralToAdicConstantH_aeval`: `integralToAdicConstantH (R(g^*) x) =
  R(g^*) (integralToAdicConstantH x)` for `x : Hⁱ(S, ℤ_ℓ)`. Proof:
  weil-conjectures' `adicConstantHPullback_integralToAdicConstantH` says the
  map intertwines the pullbacks; `map_aeval_apply` of
  `Langlands.Geometry.LambdaAdicTorsionBound` passes to polynomials.
- `reduction_aeval`: `reduction (R(g^*) x) = R(g^*) (reduction x)`. Proof:
  the same, from weil-conjectures' `reduction_integralAdicHPullback`.

## Uniform annihilation

- `exists_pow_smul_aeval_finiteAdicH_eq_zero`: let `S` be quasi-compact and
  quasi-separated with all groups `Hⁿ(S, ℤ/ℓᵐ)` finite, and let `R` be an
  integer polynomial with `R(g^*) = 0` on `Hⁱ(S, ℚ̄_ℓ)`. Then there is `c`
  such that `ℓᶜ • R(g^*) y = 0` for every `m` and every
  `y : Hⁱ(S, ℤ/ℓᵐ)`.

  Proof. By weil-conjectures' `module_finite_integralAdicH`, every
  `Hⁿ(S, ℤ_ℓ)` is a finitely generated `ℤ_ℓ`-module, so (by
  `exists_pow_smul_eq_zero_of_finite`) a power `ℓ^{e₁}` kills the `ℓ`-power
  torsion of `Hⁱ⁺¹(S, ℤ_ℓ)` and a power `ℓ^{e₀}` that of `Hⁱ(S, ℤ_ℓ)`; take
  `c = e₁ + e₀`. Given `y`, the Bockstein argument of weil-conjectures
  (`pow_smul_mem_range_reduction`) gives `x : Hⁱ(S, ℤ_ℓ)` with
  `reduction x = ℓ^{e₁} • y`. The class `R(g^*) x` maps to
  `R(g^*) (integralToAdicConstantH x) = 0` in `Hⁱ(S, ℚ̄_ℓ)`; since this map
  is a base change to `ℚ̄_ℓ` (weil-conjectures'
  `isBaseChange_integralToAdicConstantH`, using quasi-compactness and
  quasi-separatedness), `exists_pow_smul_eq_zero_of_isBaseChange` makes
  `R(g^*) x` an `ℓ`-power torsion class, killed by `ℓ^{e₀}`. Hence
  `ℓ^{e₀} • ℓ^{e₁} • R(g^*) y = ℓ^{e₀} • R(g^*) (reduction x) =
  reduction (ℓ^{e₀} • R(g^*) x) = 0`, using that `R(g^*)` is `ℤ_ℓ`-linear
  and `reduction_aeval`.

## Additive form and finite products of coefficients

The groups `Hⁱ(S, ℤ/ℓᵐ)` are by definition the pro-étale cohomology groups
`Hⁱ(S_proét, C(-, ℤ_ℓ / ℓᵐ))` of the sheaf of continuous maps to the discrete
group `ℤ_ℓ / ℓᵐ` (`ℤ_[ℓ] ⧸ powOpenAddSubgroup ℓ m`), and `finiteAdicHPullback`
is weil-conjectures' `continuousSheafHPullback` with its `ℤ_ℓ`-linearity
recorded. Below, `g^*` on `Hⁱ(S_proét, C(-, A))` is viewed as a `ℤ`-linear
endomorphism (`AddMonoidHom.toIntLinearMap`), and `N • -` is multiplication
by a natural number.

- `aeval_finiteAdicHPullback_apply`: `R(g^*)` on `Hⁱ(S, ℤ/ℓᵐ)` agrees with
  `R` of the underlying additive endomorphism `continuousSheafHPullback`
  (`aeval_apply_congr`).
- `exists_nsmul_aeval_continuousSheafHPullback_eq_zero`: under the
  hypotheses of `exists_pow_smul_aeval_finiteAdicH_eq_zero`, there is `c`
  with `ℓᶜ • R(g^*) y = 0` for every `m` and every
  `y : Hⁱ(S_proét, C(-, ℤ_ℓ / ℓᵐ))`, where `ℓᶜ` now acts as a natural number
  and `g^*` is `continuousSheafHPullback`. Proof: the previous lemma and
  `(ℓᶜ : ℤ_ℓ) • y = ℓᶜ • y` (`Nat.cast_smul_eq_nsmul`).
- `nsmul_aeval_continuousSheafHPullback_pi_eq_zero`: let `(Bₖ)` be a finite
  family of discrete topological abelian groups, `N : ℕ`, and suppose
  `N • R(g^*) y = 0` for every `k` and every
  `y : Hⁱ(S_proét, C(-, Bₖ))`. Then `N • R(g^*) z = 0` for every
  `z : Hⁱ(S_proét, C(-, ∏ₖ Bₖ))`. Proof: with the projections `πₖ` and the
  inclusions `ιₖ` (continuous, the factors being discrete),
  `∑ₖ ιₖ ∘ πₖ = id`; weil-conjectures' `continuousSheafMap_sum`,
  `continuousSheafMap_comp` and the additivity of `Sheaf.H.map` give
  `z = ∑ₖ ιₖ(πₖ z)` in cohomology. The maps `ιₖ` commute with `g^*`
  (weil-conjectures' `continuousSheafHPullback_map`), hence with `R(g^*)`
  (`map_aeval_apply`), so `N • R(g^*) z = ∑ₖ ιₖ (N • R(g^*) (πₖ z)) = 0`.


## Finite abelian `ℓ`-groups

- `zmodPowAddEquiv ℓ m : ZMod (ℓᵐ) ≃+ ℤ_ℓ / ℓᵐ`: the reduction
  `PadicInt.toZModPow m : ℤ_ℓ ⟶ ℤ/ℓᵐ` is surjective with kernel `ℓᵐ ℤ_ℓ`
  (Mathlib's `PadicInt.ker_toZModPow`).
- `exists_addEquiv_pi_quotient ℓ G N`: a finite abelian group `G` with
  `ℓᴺ • x = 0` for all `x` is isomorphic to `∏ₖ ℤ_ℓ / ℓ^{mₖ}` for a finite
  family `(mₖ)`. Proof: by Mathlib's structure theorem
  (`AddCommGroup.equiv_directSum_zmod_of_finite`),
  `G ≃ ⨁ₖ ℤ/pₖ^{eₖ}` with primes `pₖ`. If `eₖ ≠ 0`, the generator of the
  `k`-th summand is killed by `ℓᴺ`, so `pₖ^{eₖ} ∣ ℓᴺ` and `pₖ = ℓ`; hence
  `pₖ^{eₖ} = ℓ^{mₖ}` with `mₖ = eₖ` if `pₖ = ℓ` and `mₖ = 0` otherwise. The
  finite direct sum is the product, and each factor is identified by
  `zmodPowAddEquiv`.
- `exists_nsmul_aeval_continuousSheafHPullback_pi_eq_zero`: under the
  hypotheses of `exists_pow_smul_aeval_finiteAdicH_eq_zero`, there is `c`
  such that, for every finite type `ι`, every family `m : ι → ℕ` and every
  `z : Hⁱ(S_proét, C(-, ∏ₖ ℤ_ℓ / ℓ^{mₖ}))`, `ℓᶜ • R(g^*) z = 0`. Proof:
  `exists_nsmul_aeval_continuousSheafHPullback_eq_zero` and
  `nsmul_aeval_continuousSheafHPullback_pi_eq_zero`; `c` does not depend on
  `ι` or `m`.
