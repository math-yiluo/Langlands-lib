import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Injectivity and image of a restriction map with a trace -/

noncomputable section

namespace Langlands.LinearAlgebra

open scoped BigOperators

variable {K V W G ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [Fintype ι]

/-- Let `r : V → W` and `t : W → V` be linear maps over a field with `t ∘ r = c` and
`r ∘ t = c' • ∑ᵢ h(gᵢ)` for nonzero `c` and `c' · #ι`, where `h : G → End W` satisfies
`h g ∘ r = r` for all `g`. Then `r` is injective with image the vectors fixed by every `h g`. -/
theorem injective_and_range_eq_fixed (r : V →ₗ[K] W) (t : W →ₗ[K] V) (h : G → W →ₗ[K] W)
    (rep : ι → G) (c c' : K) (hc : c ≠ 0) (hc' : c' * (Fintype.card ι : K) ≠ 0)
    (h1 : t ∘ₗ r = c • LinearMap.id) (h2 : r ∘ₗ t = c' • ∑ i, h (rep i))
    (h3 : ∀ g, h g ∘ₗ r = r) :
    Function.Injective r ∧ Set.range r = {y | ∀ g, h g y = y} := by
  refine ⟨fun x y hxy => ?_, Set.Subset.antisymm ?_ ?_⟩
  · have hx := LinearMap.congr_fun h1 x
    have hy := LinearMap.congr_fun h1 y
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hx hy
    rw [hxy, hy] at hx
    have hx' := congrArg (fun v : V => c⁻¹ • v) hx
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hx'.symm
  · rintro _ ⟨x, rfl⟩ g
    exact LinearMap.congr_fun (h3 g) x
  · intro y hy
    refine ⟨(c' * (Fintype.card ι : K))⁻¹ • t y, ?_⟩
    have h2y := LinearMap.congr_fun h2 y
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply] at h2y
    have hsum : ∑ i, h (rep i) y = (Fintype.card ι : K) • y := by
      simp only [Set.mem_ofPred_eq] at hy
      simp only [hy, Finset.sum_const, Finset.card_univ]
      exact (Nat.cast_smul_eq_nsmul K _ _).symm
    rw [map_smul, h2y, hsum, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hc', one_smul]

/-! ## Restriction maps obtained by extension of scalars -/

section BaseChange

open CategoryTheory
open scoped TensorProduct

/-- Extension of scalars commutes with natural multiples. -/
theorem baseChange_nsmul {R A M N : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] (k : ℕ) (f : M →ₗ[R] N) :
    (k • f).baseChange A = k • f.baseChange A :=
  map_nsmul (LinearMap.baseChangeHom R A M N) k f

/-- Extension of scalars commutes with finite sums. -/
theorem baseChange_sum {R A M N : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] {κ : Type*} (s : Finset κ)
    (f : κ → M →ₗ[R] N) :
    (∑ i ∈ s, f i).baseChange A = ∑ i ∈ s, (f i).baseChange A :=
  map_sum (LinearMap.baseChangeHom R A M N) f s

variable {R Λ : Type*} [CommRing R] [Field Λ] [CharZero Λ] [Algebra R Λ] [Nonempty ι]

/-- `injective_and_range_eq_fixed` for maps obtained by extension of scalars along `R → Λ` to a
field of characteristic zero: let `R₀ : X ⟶ Y` and `τ : Y ⟶ X` be maps of `R`-modules with
`R₀ ≫ τ = N₁` and `τ ≫ R₀ = N₂ • ∑ᵢ S(gᵢ)` for nonzero natural numbers `N₁, N₂`. If
`r = c_r • (Λ ⊗ R₀)` and `h g = c_h • (Λ ⊗ S g)` for nonzero `c_r, c_h`, and `h g ∘ r = r` for all
`g`, then `r` is injective with image the vectors fixed by every `h g`. -/
theorem injective_and_range_eq_fixed_of_baseChange {X Y : ModuleCat R} (R₀ : X ⟶ Y)
    (τ : Y ⟶ X) (S : G → (Y ⟶ Y)) (rep : ι → G) (N₁ N₂ : ℕ) (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0)
    (h1 : R₀ ≫ τ = N₁ • 𝟙 X) (h2 : τ ≫ R₀ = N₂ • ∑ i, S (rep i))
    (r : Λ ⊗[R] X →ₗ[Λ] Λ ⊗[R] Y) (h : G → Λ ⊗[R] Y →ₗ[Λ] Λ ⊗[R] Y) (cr ch : Λ)
    (hcr : cr ≠ 0) (hch : ch ≠ 0) (hr : r = cr • R₀.hom.baseChange Λ)
    (hh : ∀ g, h g = ch • (S g).hom.baseChange Λ) (h3 : ∀ g, h g ∘ₗ r = r) :
    Function.Injective r ∧ Set.range r = {y | ∀ g, h g y = y} := by
  have hS : ∀ g, (S g).hom.baseChange Λ = ch⁻¹ • h g := fun g => by
    rw [hh, smul_smul, inv_mul_cancel₀ hch, one_smul]
  refine injective_and_range_eq_fixed r (τ.hom.baseChange Λ) h rep (cr * N₁)
    (cr * N₂ * ch⁻¹) ?_ ?_ ?_ ?_ h3
  · exact mul_ne_zero hcr (Nat.cast_ne_zero.2 hN₁)
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hcr (Nat.cast_ne_zero.2 hN₂))
      (inv_ne_zero hch)) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · rw [hr, LinearMap.comp_smul, ← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, h1,
      ModuleCat.hom_nsmul, ModuleCat.hom_id, baseChange_nsmul, LinearMap.baseChange_id,
      ← Nat.cast_smul_eq_nsmul Λ, smul_smul]
  · rw [hr, LinearMap.smul_comp, ← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, h2,
      ModuleCat.hom_nsmul, ModuleCat.hom_sum, baseChange_nsmul, baseChange_sum]
    simp only [hS]
    rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul Λ, smul_smul, smul_smul]

end BaseChange

end Langlands.LinearAlgebra
