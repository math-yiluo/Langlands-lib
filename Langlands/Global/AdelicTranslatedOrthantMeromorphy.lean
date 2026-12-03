import Langlands.Analysis.Meromorphic.RootFactorization
import Langlands.Global.AdelicTruncatedEisensteinPairing

/-! # Meromorphy of a translated orthant formula

The continued Laplace integral of a polynomial on a translated orthant
is a finite sum of holomorphic numerators divided by products of powers
of affine spectral coordinates.
-/

noncomputable section

open Set
open scoped Manifold

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Analysis.Meromorphic

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

omit [FiniteDimensional ℂ X] in
private theorem entire_affine (a : X →ₗ[ℂ] ℂ) (b : ℂ) :
    IsEntireInCoordinates (fun x => b + a x) := by
  intro n e
  exact (differentiable_const b).add ((a.comp e.toLinearMap).toContinuousLinearMap.differentiable)

omit [FiniteDimensional ℂ X] in
private theorem openDense_affine_ne_zero (a : X →ₗ[ℂ] ℂ) {b : ℂ} (hb : b ≠ 0) :
    IsOpenDenseInCoordinates {x | b + a x ≠ 0} := by
  intro n e
  let g (w : Fin n → ℂ) := b + a (e w)
  have hg : Differentiable ℂ g := entire_affine a b n e
  change IsOpen {w | g w ≠ 0} ∧ Dense {w | g w ≠ 0}
  refine ⟨isOpen_ne_fun hg.continuous continuous_const, dense_iff_inter_open.mpr ?_⟩
  intro U hU hUn
  by_contra hn
  have hz : EqOn g 0 U := fun w hw => by
    by_contra hne
    exact hn ⟨w, hw, hne⟩
  have h := differentiableOn_eqOn_zero_of_isPreconnected hg.differentiableOn
    isOpen_univ isPreconnected_univ hU (subset_univ U) hUn hz (mem_univ 0)
  exact hb (by simpa only [g, map_zero, add_zero, Pi.zero_apply] using h)

private theorem affineFormula_div {f g : X → ℂ} {D : Set X}
    (hf : IsEntireInCoordinates f) (hg : IsEntireInCoordinates g)
    (hD : IsOpenDenseInCoordinates D) (hne : ∀ x ∈ D, g x ≠ 0) (hg₀ : g 0 ≠ 0) :
    IsMeromorphicInCoordinatesOn (fun x => f x / g x) D := by
  refine ⟨inferInstance, fun n e => ⟨(hD n e).1, (hD n e).2, ?_, ?_⟩⟩
  · apply isHolomorphicOn_of_differentiableOn
    simp only [div_eq_mul_inv, Function.comp_def]
    exact (hf n e).differentiableOn.mul ((hg n e).differentiableOn.inv (fun w hw => hne (e w) hw))
  · intro w
    refine ⟨univ, isOpen_univ, isConnected_univ, mem_univ w, g ∘ e, f ∘ e,
      (hg n e).differentiableOn.mdifferentiableOn,
      ⟨0, mem_univ 0, by simpa only [Function.comp_apply, map_zero] using hg₀⟩,
      isHolomorphicOn_of_differentiableOn (hf n e).differentiableOn, fun t ht => ?_⟩
    change g (e t) * (f (e t) / g (e t)) = f (e t)
    exact mul_div_cancel₀ _ (hne (e t) ht.1)

/-- The translated negative-orthant formula with affine spectral coordinates
is meromorphic. If all the unshifted coordinates are nonzero, its common
domain of holomorphy contains zero. -/
def TranslatedOrthantMeromorphyStatement : Prop :=
  ∀ (X : Type*) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (ι : Type*) [Fintype ι] (a : ι → X →ₗ[ℂ] ℂ) (b : ι → ℂ),
    (∀ α, b α ≠ 0) → ∀ (a₀ : X →ₗ[ℂ] ℂ) (b₀ : ℂ) (P : MvPolynomial ι ℂ),
    let D : Set X := {x | ∀ α, b α + a α x ≠ 0}
    IsMeromorphicInCoordinatesOn
      (fun x => Complex.exp (b₀ + a₀ x) *
        negativeOrthantRegularizedIntegral (fun α => b α + a α x) P) D ∧ 0 ∈ D

theorem translatedOrthantMeromorphy : TranslatedOrthantMeromorphyStatement := by
  classical
  intro X _ _ _ ι _ a b hb a₀ b₀ P D
  have hD₀ : (0 : X) ∈ D := by
    simp only [D, mem_ofPred_eq, map_zero, add_zero]
    exact hb
  have hD : IsOpenDenseInCoordinates D := by
    have he : D = ⋂ α, {x | b α + a α x ≠ 0} := by
      ext x
      simp [D]
    rw [he]
    exact isOpenDenseInCoordinates_iInter_of_finite fun α => openDense_affine_ne_zero (a α) (hb α)
  let num (k : ι →₀ ℕ) := P.coeff k * ∏ α, ((-1 : ℂ) ^ k α * ((k α).factorial : ℂ))
  let den (k : ι →₀ ℕ) (x : X) := ∏ α, (b α + a α x) ^ (k α + 1)
  have hne (k : ι →₀ ℕ) (x : X) (hx : x ∈ D) : den k x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α _ => pow_ne_zero _ (hx α)
  have hterm (k : ι →₀ ℕ) :
      IsMeromorphicInCoordinatesOn (fun x => (Complex.exp (b₀ + a₀ x) * num k) / den k x) D := by
    refine affineFormula_div (fun n e => ?_) (fun n e => ?_) hD (hne k) (hne k 0 hD₀)
    · exact ((entire_affine a₀ b₀ n e).cexp).mul_const _
    · have hprod (s : Finset ι) :
          Differentiable ℂ (fun w : Fin n → ℂ => ∏ α ∈ s, (b α + a α (e w)) ^ (k α + 1)) := by
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.prod_empty] using differentiable_const (1 : ℂ)
        | insert α s ha ih =>
          simp only [Finset.prod_insert ha]
          exact ((entire_affine (a α) (b α) n e).pow (k α + 1)).mul ih
      exact hprod Finset.univ
  refine ⟨?_, hD₀⟩
  convert IsMeromorphicInCoordinatesOn.sum P.support hD (fun k _ => hterm k) using 1
  funext x
  rw [negativeOrthantRegularizedIntegral, Finset.mul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [num, den, orthantFactor, Finset.prod_div_distrib, ← mul_div_assoc]

end Langlands.Global
