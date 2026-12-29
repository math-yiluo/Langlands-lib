import Langlands.FieldTheory.FunctionFieldForms
import Langlands.FieldTheory.DimensionLEOne
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The norm criterion over geometric function fields -/

noncomputable section
namespace Langlands.FieldTheory
open Module
open scoped Classical
universe u

set_option maxHeartbeats 1000000

section Coordinates
variable {K E L : Type*} [Field K] [Field E] [Field L]
  [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
  [FiniteDimensional E L] [IsGalois E L]
  {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Coefficients of a linear coordinate of the product of Galois conjugates,
after a linear substitution. -/
def normCoefficients (F : (σ → K) →ₗ[K] L) (φ : L →ₗ[K] K)
    (w : (L ≃ₐ[E] L) → σ) : K :=
  φ (∏ g : L ≃ₐ[E] L, g (F (Pi.single (w g) 1)))

theorem tensorForm_normCoefficients (F : (σ → K) →ₗ[K] L) (φ : L →ₗ[K] K)
    (x : σ → K) :
    tensorForm (normCoefficients (E := E) F φ) x =
      φ (algebraMap E L (Algebra.norm E (F x))) := by
  have h (g : L ≃ₐ[E] L) : g (F x) =
      ∑ i, algebraMap K L (x i) * g (F (Pi.single i 1)) := by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : (Pi.single i (x i) : σ → K) = x i • Pi.single i (1 : K) := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [he, map_smul, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply K E L,
      AlgEquiv.commutes]
  rw [Algebra.norm_eq_prod_automorphisms]
  simp_rw [h]
  rw [Fintype.prod_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem norm_difference_form (F G : (σ → K) →ₗ[K] L) (a : E) (φ : E →ₗ[K] K) :
    ∃ c : ((L ≃ₐ[E] L) → σ) → K, ∀ x, tensorForm c x =
      φ (Algebra.norm E (F x) - a * Algebra.norm E (G x)) := by
  let i := (IsScalarTower.toAlgHom K E L).toLinearMap
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap E L).injective)
  have h (z : E) : p (algebraMap E L z) = z := DFunLike.congr_fun hp z
  let l := φ.comp p
  let r := (φ.comp (LinearMap.mulLeft K a)).comp p
  refine ⟨fun w => normCoefficients F l w - normCoefficients G r w, fun x => ?_⟩
  have he : tensorForm (fun w => normCoefficients (E := E) F l w - normCoefficients G r w) x =
      tensorForm (normCoefficients (E := E) F l) x - tensorForm (normCoefficients (E := E) G r) x := by
    simp [tensorForm, sub_mul, Finset.sum_sub_distrib]
  rw [he, tensorForm_normCoefficients, tensorForm_normCoefficients]
  simp [l, r, h]

end Coordinates

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- Norms on units are surjective for finite Galois extensions of any
finite extension of the rational function field. -/
theorem functionField_norm_surjective (E L : Type u) [Field E] [Field L]
    [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E]
    [Algebra E L] [FiniteDimensional E L] [IsGalois E L] :
    Function.Surjective (Units.map (Algebra.norm E : L →* E)) := by
  intro a
  let K := RatFunc k
  let : Algebra K L := ((algebraMap E L).comp (algebraMap K E)).toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional K L := FiniteDimensional.trans K E L
  let σ := Fin (finrank K (L × K))
  let τ := Fin (finrank K E)
  let e : (σ → K) ≃ₗ[K] L × K := (Module.finBasis K (L × K)).equivFun.symm
  let b : E ≃ₗ[K] (τ → K) := (Module.finBasis K E).equivFun
  let F := (LinearMap.fst K L K).comp e.toLinearMap
  let G := (Algebra.linearMap K L).comp ((LinearMap.snd K L K).comp e.toLinearMap)
  choose c hc using fun j : τ =>
    norm_difference_form F G a.val ((LinearMap.proj j).comp b.toLinearMap)
  have hn : Fintype.card τ * Fintype.card (L ≃ₐ[E] L) < Fintype.card σ := by
    unfold τ σ
    rw [Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, finrank_mul_finrank, Module.finrank_prod, finrank_self]
    exact Nat.lt_succ_self _
  obtain ⟨x, hx, hcx⟩ := tensorForm.rational_zero c hn
  have he : Algebra.norm E (F x) = a.val * Algebra.norm E (G x) := by
    apply sub_eq_zero.mp
    apply b.injective
    rw [map_zero]
    exact funext fun j => (hc j x).symm.trans (hcx j)
  have hg : G x ≠ 0 := by
    intro hz
    have h₁ : (e x).1 = 0 := Algebra.norm_eq_zero_iff.mp
      (he.trans (by rw [hz, Algebra.norm_eq_zero_iff.mpr rfl, mul_zero]))
    have h₂ : (e x).2 = 0 := (algebraMap K L).injective (hz.trans (map_zero _).symm)
    exact hx (e.injective (by rw [map_zero]; exact Prod.ext h₁ h₂))
  have hgn : Algebra.norm E (G x) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hg
  have hf : F x ≠ 0 := Algebra.norm_ne_zero_iff.mp (he.symm ▸ mul_ne_zero a.ne_zero hgn)
  refine ⟨Units.mk0 (F x) hf / Units.mk0 (G x) hg, ?_⟩
  rw [map_div, div_eq_iff_eq_mul]
  exact Units.ext he

/-- The finite-separable norm criterion holds after any finite extension
of `k(X)`, including inseparable ones. -/
theorem functionField_dimensionLEOne (K : Type u) [Field K] [Algebra (RatFunc k) K]
    [FiniteDimensional (RatFunc k) K] : HasDimensionLEOne K := by
  intro E _ _ _ _ L _ _ _ _
  let : Algebra (RatFunc k) E := ((algebraMap K E).comp (algebraMap (RatFunc k) K)).toAlgebra
  let : IsScalarTower (RatFunc k) K E := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional (RatFunc k) E := FiniteDimensional.trans (RatFunc k) K E
  exact functionField_norm_surjective k E L

end Langlands.FieldTheory
