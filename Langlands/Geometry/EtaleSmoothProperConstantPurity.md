# Purity for constant coefficients from purity of lisse Weil sheaves

The module `Langlands.Geometry.EtaleSmoothProperConstantPurity` proves
`constantSystemPurity_of_smoothLisseWeilSheafPurity`: purity of lisse Weil
sheaves on smooth proper schemes over a finite field
(`SmoothLisseWeilSheafPurityStatement` of
`Langlands.Geometry.EtaleSmoothProperPurityInputs`) implies
`ConstantSystemPurityStatement` of `Langlands.Geometry.EtaleSmoothProperPurity`,
purity for constant coefficients (Deligne, *La conjecture de Weil. II*,
Publ. Math. IHÉS 52 (1980), Corollaire 3.3.9, printed p. 207). It then proves
`ConstantSystemPurityStatement` itself as `constantSystemPurity`, by applying
`constantSystemPurity_of_smoothLisseWeilSheafPurity` to the Library's
`smoothLisseWeilSheafPurity` of `Langlands.Geometry.SmoothLisseWeilSheafPurity`,
which proves `SmoothLisseWeilSheafPurityStatement`. Both theorems are in the
namespace `Langlands.Geometry.EtaleSmoothProperPurity`.

## The statement proved

`ConstantSystemPurityStatement` says: let `k` be a finite field, `Ω` an algebraic
closure, `f₀ : X₀ ⟶ Spec k` smooth and proper, and `X` the base change of `X₀`
to `Ω`, given by a pullback square with projections `pr : X ⟶ X₀` and
`s : X ⟶ Spec Ω`. Let `𝒪` be a complete discrete valuation ring of
characteristic zero with finite residue field of characteristic different from
that of `k`, `K` its fraction field, and `L` a lisse reduction system of sheaves
of `𝒪`-modules on `X₀` whose level `n` is isomorphic to the constant sheaf
`𝒪 / 𝔪^{n+1}`. For `j > 0`, a lift `Fj : X ⟶ X` of the `j`-th power of the
Frobenius of `X₀` over `k` that fixes `s`, an embedding `ι : K → ℂ` and a degree
`i`, every eigenvalue of the Frobenius operator `frobeniusOperator` on
`K ⊗ lim_n Hⁱ(X, pr^* L_n)`, extended to `ℂ` by `ι`, is a Weil number of weight
`i` for `|k|ʲ`.

## The proof

The proof does not use the transition maps of `L`, nor that `L` is lisse or `𝒪`
complete. It goes through an integer polynomial `Q` whose complex roots are Weil
numbers and which kills the Frobenius operator up to a fixed power of `ℓ` on
every level. Let `ℓ` be the characteristic of the residue field of `𝒪`.
It is a prime different from the characteristic of `k`, and `ℓ ∈ 𝔪`.

1. **The polynomial.** Let `X̄ = f₀.geometricFiber` be the package's geometric
   fibre of `X₀` over the algebraic closure `AlgebraicClosure k`, and `γ` its
   geometric Galois Frobenius. By
   `exists_intPolynomial_aeval_adicConstantHPullback_eq_zero` of
   `Langlands.Geometry.LambdaAdicConstantFrobeniusPolynomial`, which uses the
   hypothesis `SmoothLisseWeilSheafPurityStatement`, there is `Q ∈ ℤ[X]` with
   `(Q ∘ Xʲ)(γ^*) = 0` on weil-conjectures' pro-étale cohomology
   `Hⁱ(X̄, ℚ̄_ℓ)` and every complex root of `Q` a Weil number of weight `i`
   for `|k|ʲ`.
2. **The geometric fibre.** `X̄` is the base change of `X₀` along
   `Spec (AlgebraicClosure k) ⟶ Spec k` (`IsPullback.of_hasPullback`), so its
   structure morphism `a : X̄ ⟶ Spec (AlgebraicClosure k)` is proper and `X̄` is
   quasi-compact and quasi-separated. Since `ℓ` is invertible in
   `AlgebraicClosure k`, the groups `Hᵠ(X̄, ℤ/ℓᵐ)` are finite
   (weil-conjectures' `finite_finiteAdicH`).
3. **Levels.** `exists_pow_smul_aeval_frobeniusOperator_app_eq_zero` of
   `Langlands.Geometry.LambdaAdicConstantFrobeniusLevel` gives `c` with
   `ℓ^c · Q(T'_n) = 0` on every `Hⁱ(X̄, pr'^* L_n)`, where `T'` is the Frobenius
   operator of `Φʲ = fibreFrobeniusPow f₀ j` (the `j`-th power of `Φ₀ × 1`) and
   `pr' = f₀.geometricFiberProj`. The derived category of étale sheaves of
   `𝒪`-modules on `X̄` used for `T'` is the standard one
   (`HasDerivedCategory.standard`).
4. **Limit.** Since `ℓ^c ≠ 0` in `K` (`𝒪` has characteristic zero and embeds
   in `K`), `aeval_baseChange_limMap_eq_zero` gives `Q(T'_K) = 0` on
   `K ⊗ lim_n Hⁱ(X̄, pr'^* L_n)`.
5. **Change of geometric fibre.** The Library's `geometricFibreIndependence`
   (`Langlands.Geometry.LambdaAdicWeilSheafFibreIndependence`), applied to the
   two pullback squares `(X, pr, s)` and `(X̄, pr', a)` with the lifts `Fj` and
   `Φʲ`, gives a `K`-linear isomorphism `e` with `e ∘ T_K = T'_K ∘ e`, where
   `T_K` is the operator of the statement. Then `e ∘ Q(T_K) = Q(T'_K) ∘ e = 0`
   (`map_aeval_apply` of `Langlands.Geometry.LambdaAdicTorsionBound`), so
   `Q(T_K) = 0`.
6. **Eigenvalues.** An eigenvalue `z` of the extension of `T_K` to `ℂ` by `ι`
   satisfies `Q(z) = 0` (`aeval_eq_zero_of_hasEigenvalue_baseChange`), so `z`
   is a Weil number of weight `i` for `|k|ʲ` by step 1.
