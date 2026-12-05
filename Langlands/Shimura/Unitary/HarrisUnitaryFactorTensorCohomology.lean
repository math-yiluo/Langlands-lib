import Langlands.Shimura.Unitary.HarrisUnitaryFactorCohomology

/-!
# Coefficients of the Harris unitary pair with a factor at the distinguished place

Let `(ρ_A, π_A)` be a module of `harrisUnitaryPair n I d` and let `(τ_K, τ)` be a module of
the one-factor pair `harrisUnitaryPair n Unit ()`. For `n ≥ 1` these are the pairs of
`U(n - 1, 1) × ∏_{i ≠ d} U(n)` and of `U(n - 1, 1)`, whose factor at `d` is noncompact for
`n ≥ 2` and is `U(0, 1) ≅ U(1)` for `n = 1`. At `n = 0` the matrix definitions give trivial
groups and zero Lie algebras. Everything below holds for every `n : ℕ`.

Let the product pair act on `B` through the component at `d`. Then the relative cohomology of
the product pair with coefficients in `A ⊗ B` is the relative cohomology of the one-factor pair
with coefficients in `A₀ ⊗ B`, where `A₀ = harrisFactorVectors` is the subspace of `A` on which
the factors away from `d` act trivially (`harrisFactorTensorCohomologyEquiv`).

See `HarrisUnitaryFactorTensorCohomology.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In the coordinates of a basis of the right factor, `f ⊗ 1` acts by `f` on each coordinate. -/
theorem equivFinsuppOfBasisRight_rTensor {M N ι : Type*} [DecidableEq ι] [AddCommGroup M]
    [Module ℂ M] [AddCommGroup N] [Module ℂ N] (b : Module.Basis ι ℂ N) (f : M →ₗ[ℂ] M) (t : M ⊗[ℂ] N) :
    TensorProduct.equivFinsuppOfBasisRight b (f.rTensor N t) =
      Finsupp.mapRange f (map_zero f) (TensorProduct.equivFinsuppOfBasisRight b t) := by
  induction t using TensorProduct.inductionOn with
  | tmul m x =>
    ext j
    simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Finsupp.mapRange_add (map_add f)]

variable (n : ℕ) {I : Type*} [DecidableEq I] (d : I)

section UnitActions

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (harrisUnitaryK n I d) V}
  {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V}
  (hcov : ∀ (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I) (v : V),
    ρ k (π X v) = π ((harrisUnitaryPair n I d).ad k X) (ρ k v))

@[simp] theorem harrisFactorVectorsUnitK_apply_coe (k : harrisUnitaryK n Unit ())
    (v : harrisFactorVectors n d ρ π) :
    (harrisFactorVectorsUnitK n d hcov k v : V) = ρ (harrisFactorKInclusion n d k) v := rfl

@[simp] theorem harrisFactorVectorsUnitLie_apply_coe (X : HarrisUnitaryLieAlgebra n Unit)
    (v : harrisFactorVectors n d ρ π) :
    (harrisFactorVectorsUnitLie n d hcov X v : V) = π (harrisFactorLieInclusion n d X) v := rfl

end UnitActions

section Tensor

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (ρA : Representation ℂ (harrisUnitaryK n I d) A)
  (πA : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ A)
  (τK : Representation ℂ (harrisUnitaryK n Unit ()) B)
  (τ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ B)

/-- `K₀,∞` acting on `A ⊗ B` by `ρ_A(k) ⊗ τ_K(k_d)`. -/
abbrev harrisFactorTensorK : Representation ℂ (harrisUnitaryK n I d) (A ⊗[ℂ] B) :=
  ρA.tprod (τK.comp (harrisFactorKProjection n d))

/-- `∏ 𝔤𝔩_n(ℂ)` acting on `A ⊗ B` by `π_A(X) ⊗ 1 + 1 ⊗ τ(X_d)`. -/
abbrev harrisFactorTensorLie :
    HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ (A ⊗[ℂ] B) :=
  lieTensorRepresentation πA (τ.comp (harrisFactorLieProjection n d))

variable {ρA πA τK τ} in
/-- The actions on `A ⊗ B` are compatible when those on `A` and on `B` are. -/
theorem harrisFactorTensor_hcov
    (hcovA : ∀ (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I) (v : A),
      ρA k (πA X v) = πA ((harrisUnitaryPair n I d).ad k X) (ρA k v))
    (hcovτ : ∀ (k : harrisUnitaryK n Unit ()) (X : HarrisUnitaryLieAlgebra n Unit) (w : B),
      τK k (τ X w) = τ ((harrisUnitaryPair n Unit ()).ad k X) (τK k w))
    (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I) (t : A ⊗[ℂ] B) :
    harrisFactorTensorK n d ρA τK k (harrisFactorTensorLie n d πA τ X t) =
      harrisFactorTensorLie n d πA τ ((harrisUnitaryPair n I d).ad k X)
        (harrisFactorTensorK n d ρA τK k t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [harrisFactorTensorK, harrisFactorTensorLie, Representation.tprod_apply,
      lieTensorRepresentation_tmul, map_add, TensorProduct.map_tmul, MonoidHom.comp_apply,
      LieHom.comp_apply]
    rw [hcovA, harrisFactorLieProjection_ad, hcovτ]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The map `A₀ ⊗ B → (A ⊗ B)₀`, `a ⊗ b ↦ a ⊗ b`. -/
def harrisFactorTensorVectorsMap :
    harrisFactorVectors n d ρA πA ⊗[ℂ] B →ₗ[ℂ]
      harrisFactorVectors n d (harrisFactorTensorK n d ρA τK) (harrisFactorTensorLie n d πA τ) :=
  ((harrisFactorVectors n d ρA πA).subtype.rTensor B).codRestrict _ fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      refine ⟨fun k hk => ?_, fun X hX => ?_⟩
      · simp [Representation.tprod_apply, hk, a.2.1 k hk]
      · simp [hX, a.2.2 X hX]
    | add x y hx hy =>
      rw [map_add]
      exact add_mem hx hy

@[simp] theorem harrisFactorTensorVectorsMap_apply_coe
    (t : harrisFactorVectors n d ρA πA ⊗[ℂ] B) :
    (harrisFactorTensorVectorsMap n d ρA πA τK τ t : A ⊗[ℂ] B) =
      (harrisFactorVectors n d ρA πA).subtype.rTensor B t := rfl

theorem harrisFactorTensorVectorsMap_injective :
    Function.Injective (harrisFactorTensorVectorsMap n d ρA πA τK τ) := by
  intro s t h
  apply Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _)
  exact congrArg Subtype.val h

theorem harrisFactorTensorVectorsMap_surjective :
    Function.Surjective (harrisFactorTensorVectorsMap n d ρA πA τK τ) := by
  classical
  rintro ⟨t, ht⟩
  let b := Module.Free.chooseBasis ℂ B
  let e := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  have hmem : ∀ j, e t j ∈ harrisFactorVectors n d ρA πA := by
    intro j
    refine ⟨fun k hk => ?_, fun X hX => ?_⟩
    · have h1 : harrisFactorTensorK n d ρA τK k = (ρA k).rTensor B := by
        rw [Representation.tprod_apply, MonoidHom.comp_apply, hk, map_one, Module.End.one_eq_id]
        rfl
      have h2 := ht.1 k hk
      rw [h1] at h2
      have h3 := congrArg (fun s => e s j) h2
      simpa only [e, equivFinsuppOfBasisRight_rTensor, Finsupp.mapRange_apply] using h3
    · have h1 : harrisFactorTensorLie n d πA τ X = (πA X).rTensor B := by
        change (πA X).rTensor B + ((τ.comp (harrisFactorLieProjection n d)) X).lTensor A = _
        rw [LieHom.comp_apply, hX, map_zero, LinearMap.lTensor_zero, add_zero]
      have h2 := ht.2 X hX
      rw [h1] at h2
      have h3 := congrArg (fun s => e s j) h2
      simpa only [e, equivFinsuppOfBasisRight_rTensor, Finsupp.mapRange_apply, map_zero,
        Finsupp.coe_zero, Pi.zero_apply] using h3
  refine ⟨∑ j ∈ (e t).support,
    (⟨e t j, hmem j⟩ : harrisFactorVectors n d ρA πA) ⊗ₜ[ℂ] b j, ?_⟩
  apply Subtype.ext
  rw [harrisFactorTensorVectorsMap_apply_coe, map_sum]
  simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype]
  calc ∑ j ∈ (e t).support, e t j ⊗ₜ[ℂ] b j = e.symm (e t) := by
        rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply]
        rfl
    _ = t := e.symm_apply_apply t

variable {ρA πA τK τ}
  (hcovA : ∀ (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I) (v : A),
    ρA k (πA X v) = πA ((harrisUnitaryPair n I d).ad k X) (ρA k v))
  (hcovτ : ∀ (k : harrisUnitaryK n Unit ()) (X : HarrisUnitaryLieAlgebra n Unit) (w : B),
    τK k (τ X w) = τ ((harrisUnitaryPair n Unit ()).ad k X) (τK k w))

/-- `A₀ ⊗ B → (A ⊗ B)₀` as an intertwiner of modules of `harrisUnitaryPair n Unit ()`. -/
def harrisFactorTensorVectorsIntertwiner :
    coefficientIntertwiners ((harrisFactorVectorsUnitK n d hcovA).tprod τK)
      (lieTensorRepresentation (harrisFactorVectorsUnitLie n d hcovA) τ)
      (harrisFactorVectorsUnitK n d (harrisFactorTensor_hcov n d hcovA hcovτ))
      (harrisFactorVectorsUnitLie n d (harrisFactorTensor_hcov n d hcovA hcovτ)) :=
  ⟨harrisFactorTensorVectorsMap n d ρA πA τK τ, mem_coefficientIntertwiners.mpr
    ⟨fun k t => by
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        apply Subtype.ext
        simp [Representation.tprod_apply, harrisFactorKProjection_inclusion]
      | add x y hx hy => simp only [map_add, hx, hy],
    fun X t => by
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        apply Subtype.ext
        simp [harrisFactorLieProjection_inclusion]
      | add x y hx hy => simp only [map_add, hx, hy]⟩⟩

/-- **Cohomology with a coefficient factor at the distinguished place.** The relative
cohomology of `harrisUnitaryPair n I d` with coefficients in `A ⊗ B`, where `B` is a module of
`harrisUnitaryPair n Unit ()` on which the product acts through the component at `d`, is
isomorphic to the relative cohomology of `harrisUnitaryPair n Unit ()` with coefficients in
`A₀ ⊗ B`. -/
def harrisFactorTensorCohomologyEquiv (q : ℕ) :
    (harrisUnitaryPair n Unit ()).tensorCohomology (harrisFactorVectorsUnitK n d hcovA)
        (harrisFactorVectorsUnitLie n d hcovA) τK τ q ≃ₗ[ℂ]
      (harrisUnitaryPair n I d).cohomology (harrisFactorTensorK n d ρA τK)
        (harrisFactorTensorLie n d πA τ) q :=
  ((harrisUnitaryPair n Unit ()).cohomologyEquivOfValues
      (harrisFactorTensorVectorsIntertwiner n d hcovA hcovτ)
      (harrisFactorTensorVectorsMap_injective n d ρA πA τK τ)
      (fun _ _ _ _ => by
        change _ ∈ LinearMap.range (harrisFactorTensorVectorsMap n d ρA πA τK τ)
        rw [LinearMap.range_eq_top.mpr (harrisFactorTensorVectorsMap_surjective n d ρA πA τK τ)]
        exact Submodule.mem_top) q).trans
    (harrisFactorCohomologyEquiv n d (harrisFactorTensor_hcov n d hcovA hcovτ) q)

include hcovA hcovτ in
/-- Nonvanishing of the cohomology transfers between the two sides of
`harrisFactorTensorCohomologyEquiv`. -/
theorem nontrivial_cohomology_iff_harrisFactorTensor (q : ℕ) :
    Nontrivial ((harrisUnitaryPair n I d).cohomology (harrisFactorTensorK n d ρA τK)
        (harrisFactorTensorLie n d πA τ) q) ↔
      Nontrivial ((harrisUnitaryPair n Unit ()).tensorCohomology
        (harrisFactorVectorsUnitK n d hcovA) (harrisFactorVectorsUnitLie n d hcovA) τK τ q) :=
  ⟨fun _ => (harrisFactorTensorCohomologyEquiv n d hcovA hcovτ q).symm.injective.nontrivial,
    fun _ => (harrisFactorTensorCohomologyEquiv n d hcovA hcovτ q).injective.nontrivial⟩

end Tensor

end Langlands.Shimura
