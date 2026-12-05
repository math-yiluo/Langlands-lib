# Complex conjugation of the coefficient system `ℂ ⊗_{L, j} W`

Module `Langlands.Shimura.Unitary.SimilitudeCoefficientConjugation`.

Let `ρ` be an algebraic representation of `GG ×_ℚ L` on an `L`-vector space `W`, and let
`j : L → ℂ` be an embedding. The module `Langlands.Shimura.Unitary.SimilitudeCoefficientModule`
defines the coefficient system `ξ_j = ℂ ⊗_{L, j} W` for the `L`-algebra structure
`j.toAlgebra` on `ℂ`, with two actions:

- `D.coefficientRepresentation ρ`, an action of `GG(ℝ)`;
- `D.coefficientLie ρ`, the differential `dρ`, an action of `𝔤_ℂ`.

This file compares `ξ_j` with `ξ_{c ∘ j}`, where `c` is complex conjugation. The conjugate-linear
bijection `z ⊗ w ↦ z̄ ⊗ w` intertwines the two actions of `GG(ℝ)` and carries `dρ(x)` to `dρ(x̄)`.
Both facts come from the naturality of an algebraic representation along a map of coefficient
algebras. The relevant map is `c`, which is a map of `L`-algebras from `(ℂ, j)` to
`(ℂ, c ∘ j)` and which fixes `ℝ`.

The two algebra structures `j.toAlgebra` and `((starRingEnd ℂ).comp j).toAlgebra` on `ℂ` are not
instances. So the statements about them write each side with its own `letI`. The generic results
below take the algebra structures as implicit (not instance-implicit) arguments, so they apply to
both.

## Naturality of the tower comparison and of the differential

Let `σ` be an algebra involution over `ℚ`, and let `S` and `T` be `L`-algebras.

- `AlgebraInvolution.changeCoefficients_towerMap` and `AlgebraInvolution.pointsMap_towerPoints`:
  the comparisons `towerMap` and `towerPoints`, from the points of `σ` over `S` to the points of
  `σ.baseChange L` over `S`, are natural along a map `f : S →ₐ[L] T`. The hypothesis supplies
  `f' : S →ₐ[ℚ] T` with the same underlying map. Both are checked on pure tensors.
- `AlgebraInvolution.AlgebraicRepresentation.rTensor_act_towerPoints`: for `g ∈ σ.Points S`,
  `(f ⊗ 1) ∘ ρ(g) = ρ(f g) ∘ (f ⊗ 1)` on `S ⊗_L W`. This follows from `pointsMap_towerPoints`
  and the naturality axiom `AlgebraicRepresentation.naturality`.
- `AlgebraInvolution.AlgebraicRepresentation.differential_map`: let `f : S →ₐ[R] T`, and assume
  that the scalar maps `S → S ⊗[R] A` and `T → T ⊗[R] A` are injective (hypotheses `hS` and
  `hT`, needed to define `dρ` over `S` and `T`). Let `X ∈ 𝔤(S)` and `Y ∈ 𝔤(T)` with
  `Y = (f ⊗ 1) X` in `T ⊗_R A`. Then
  `dρ(Y) ∘ (f ⊗ 1) = (f ⊗ 1) ∘ dρ(X)`. The multiplier of `Y` is `f` applied to the multiplier
  of `X`, by `changeCoefficients_involution`, `changeCoefficients_scalar` and `lieMultiplier_eq`.
  The statement then follows from `tangentDifferential_congr` and `tangentDifferential_map` of
  the module `Langlands.Shimura.Coefficients.AlgebraicDifferential`.

## `e ⊗ 1` as a semilinear bijection

`semilinearRTensor e he W : S ⊗[R] W ≃ₛₗ[τ] T ⊗[R] W` is defined for an isomorphism
`e : S ≃ₐ[R] T` of `R`-algebras and a ring homomorphism `τ` with `e s = τ s` (`he`). It is the
map `e ⊗ 1`, and it is `τ`-semilinear for the actions of `S` and `T` on the left factor. Its
inverse is `e⁻¹ ⊗ 1`. The lemmas `semilinearRTensor_apply` and `semilinearRTensor_tmul` give its
values. `semilinearRTensor_baseChange` states that it commutes with `1 ⊗ g` for every `R`-linear
`g`.

## The conjugation `ξ_j → ξ_{c ∘ j}`

- `CentralSimpleUnitaryData.conjRatAlgHom` is complex conjugation as a map of `ℚ`-algebras.
  `conjRatAlgHom_comp_ofReal` states that it fixes the image of `ℝ`.
- `changeCoefficients_conj_complexLieLinear`: the image of `x̄` in `ℂ ⊗_ℚ A` is the
  scalar-conjugate of the image of `x ∈ 𝔤_ℂ`. Here `x̄ = D.complexLieConj x` (module
  `Langlands.Shimura.Unitary.SimilitudeComplexConjugation`). The proof checks this on
  `x = z ⊗ X`, using `conjRatAlgHom_comp_ofReal` for the real vector `X`.
- `conjAlgEquiv j` is complex conjugation as an isomorphism of `L`-algebras from `(ℂ, j)` to
  `(ℂ, c ∘ j)`. `conjAlgHom j` is the underlying map of `L`-algebras.
- `coefficientConj j W := semilinearRTensor (conjAlgEquiv j) _ W` is the conjugate-linear
  bijection `ℂ ⊗_{L, j} W → ℂ ⊗_{L, c ∘ j} W`, `z ⊗ w ↦ z̄ ⊗ w` (`coefficientConj_tmul`).
  `coefficientConj_baseChange` states that it commutes with `1 ⊗ g` for every `L`-linear map
  `g : V → V`.
- `coefficientConj_coefficientRepresentation`: for `k ∈ GG(ℝ)`,
  `c(ρ_j(k) y) = ρ_{c∘j}(k) c(y)`. The proof applies `rTensor_act_towerPoints` with
  `f = conjAlgHom j` and `f' = conjRatAlgHom` to the image of `k` in `GG(ℂ)`. That image is fixed
  by `conjRatAlgHom`, by `conjRatAlgHom_comp_ofReal`.
- `coefficientConj_coefficientLie`: for `x ∈ 𝔤_ℂ`, `c(dρ_j(x) y) = dρ_{c∘j}(x̄) c(y)`. The proof
  applies `differential_map` with `f = conjAlgHom j`; both injectivity hypotheses are
  `D.injective_algebraMap_complex L`, for the structures `j` and `c ∘ j`. The hypothesis
  `Y = (f ⊗ 1) X` comes from `changeCoefficients_towerMap` and
  `changeCoefficients_conj_complexLieLinear`.
