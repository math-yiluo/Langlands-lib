# Integer polynomials in the Frobenius operator on constant coefficients, level by level

The module `Langlands.Geometry.LambdaAdicConstantFrobeniusLevel` passes an
integer polynomial identity for the Frobenius on weil-conjectures' pro-étale
cohomology `Hⁱ(X̄, ℚ̄_ℓ)` of a geometric fibre `X̄` to the Frobenius operator
`frobeniusOperator` (of `Langlands.Geometry.EtaleSmoothProperPurity`) on the
étale cohomology `Hⁱ(X̄, pr^* L_n)` of a system of constant sheaves
`L_n ≅ 𝒪 / 𝔪^{n+1}`, with one power of `ℓ` lost that does not depend on `n`. It
then passes the identity to `K ⊗ lim_n` and to the eigenvalues of the
complexified operator. The module is internal and asserts no result from the
literature. It is a step towards the purity of the cohomology with constant
coefficients of a smooth proper scheme over a finite field (Deligne,
*La conjecture de Weil. II*, Corollaire 3.3.9).

Notation: for a polynomial `Q ∈ ℤ[X]` and an endomorphism `a` of an abelian
group, `Q(a) = aeval a Q`. All declarations are in the namespace
`Langlands.Geometry.LambdaAdicConstantFrobeniusLevel`.

## Inverse limits and scalar extension

Let `R` be a commutative ring, `D : ℕᵒᵖ ⥤ ModuleCat R` an inverse system and
`T : D ⟶ D` an endomorphism, with components `T_n`.

- `nsmul_aeval_limMap_eq_zero`: if `N · Q(T_n) = 0` on `D_n` for every `n`,
  then `N · Q(lim T) = 0` on `lim D`, where `lim T = limMap T`. Proof: elements
  of the limit are determined by their projections (`Concrete.limit_ext`); the
  projections intertwine `lim T` with `T_n` (`limMap_π`) and hence `Q(lim T)`
  with `Q(T_n)` (`map_aeval_apply` of `Langlands.Geometry.LambdaAdicTorsionBound`).
- `aeval_baseChange_limMap_eq_zero`: if moreover `K` is a field and an
  `R`-algebra with `N ≠ 0` in `K`, then `Q(T_K) = 0` on `K ⊗_R lim D`, where
  `T_K` is the scalar extension of `lim T`. Proof: `Q(T_K)` is the scalar
  extension of `Q(lim T)` (`aeval_baseChange` of
  `Langlands.Geometry.LambdaAdicEigenvalues`); the scalar extension of
  `N · Q(lim T) = 0` gives `N · Q(T_K) = 0`, and `N` is invertible in `K`.
- `aeval_eq_zero_of_hasEigenvalue_baseChange`: if `f` is an endomorphism of a
  `K`-vector space with `Q(f) = 0` and `ι : K → ℂ` a ring homomorphism, every
  eigenvalue `z` of the extension of `f` to `ℂ ⊗_K V` along `ι` satisfies
  `Q(z) = 0`. Proof: `isRoot_of_hasEigenvalue_baseChange_of_aeval_eq_zero` of
  `Langlands.Geometry.LambdaAdicEigenvalues`, applied to the image of `Q` in
  `K[X]`.

## The levels on the geometric fibre

Let `k` be a finite field, `f₀ : X₀ ⟶ Spec k`, `X̄ = f₀.geometricFiber` the
geometric fibre with projection `pr = f₀.geometricFiberProj`, `γ` its geometric
Galois Frobenius `f₀.geometricGaloisFrobenius` and `Φʲ = fibreFrobeniusPow f₀ j`
(of `Langlands.Geometry.EtaleConstantFrobeniusComparison`) the `j`-th power of
the Frobenius `Φ₀ × 1` of `X̄`. Let `𝒪` be a commutative ring and
`L : ℕᵒᵖ ⥤ ModuleSheaf X₀ 𝒪` a system of étale sheaves of `𝒪`-modules.

- `fibreFrobeniusCoefficient f₀ L j`: the coefficient `(Φʲ)^* pr^* L ⟶ pr^* L`
  built from the Library's `frobeniusCoefficient`, in the form used by the
  statements of `Langlands.Geometry.EtaleSmoothProperPurity`. The Frobenius
  operator `T_n` below is `frobeniusOperator` with this coefficient, at level `n`.
- `frobeniusOperator_app`: at level `n`, `T_n` is
  `cohomologyPullbackWithCoefficients` along `Φʲ` with the coefficient
  `frobeniusCoefficient` at `L_n`. Proof: unfolding the definitions.
- `pow_nsmul_quotient_eq_zero`: in a local ring `𝒪` with `ℓ ∈ 𝔪`, `ℓ^{n+1}`
  kills `𝒪 / 𝔪^{n+1}`, since `ℓ^{n+1} ∈ 𝔪^{n+1}`.
- `exists_pow_smul_aeval_frobeniusOperator_app_eq_zero` (uniform annihilation):
  let `𝒪` be local and noetherian with finite residue field, `ℓ` a prime with
  `ℓ ∈ 𝔪`, `X̄` quasi-compact and quasi-separated with all groups
  `Hᵠ(X̄, ℤ/ℓᵐ)` (`FiniteAdicH`) finite, and let every level `L_n` be isomorphic
  to the constant sheaf `𝒪 / 𝔪^{n+1}`. Let `Q ∈ ℤ[X]` with `(Q ∘ Xʲ)(γ^*) = 0`
  on `Hⁱ(X̄, ℚ̄_ℓ)` for the pullback `γ^* = adicConstantHPullback ℓ γ i`, and
  `j > 0`. Then there is `c` such that `ℓ^c · Q(T_n) = 0` on
  `Hⁱ(X̄, pr^* L_n)` for every `n`.

  Proof. `exists_nsmul_aeval_continuousSheafHPullback_pi_eq_zero` of
  `Langlands.Geometry.EtaleAdicFrobeniusPolynomial` gives `c` with
  `ℓ^c · (Q ∘ Xʲ)(γ^*) = 0` on `Hⁱ(X̄_proét, C(-, A))` for every finite product
  `A = ∏ₖ ℤ_ℓ/ℓ^{mₖ}`, uniformly in the product. Fix `n` and an isomorphism
  `α : L_n ≅ (𝒪/𝔪^{n+1})_{X₀}`. The finite group `M = 𝒪/𝔪^{n+1}` is killed by
  `ℓ^{n+1}`, so it is additively isomorphic to such a product `A`
  (`exists_addEquiv_pi_quotient`). Let `Ψ` be the composite of the map induced
  on `Hⁱ(X̄, -)` by the isomorphism `pr^* L_n ≅ pr^* M_{X₀} ≅ M_{X̄}` and
  `constantToContinuousH : Hⁱ(X̄, M_{X̄}) → Hⁱ(X̄_proét, C(-, A))` (of
  `Langlands.Geometry.EtaleConstantFrobeniusComparison`, injective since `X̄`
  is quasi-compact and quasi-separated). By `constantToContinuousH_frobenius`,
  `Ψ ∘ T_n = (γ^*)ʲ ∘ Ψ`, so `Ψ ∘ Q(T_n) = (Q ∘ Xʲ)(γ^*) ∘ Ψ`, and
  `Ψ(ℓ^c · Q(T_n) y) = ℓ^c · (Q ∘ Xʲ)(γ^*)(Ψ y) = 0`. Injectivity of `Ψ`
  concludes.
