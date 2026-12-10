import Langlands.Global.SimilitudeCofiniteIntegralConjugacy
import Mathlib.Algebra.Ring.Action.ConjAct

/-! # Integral intertwiners of a hermitian twist -/

noncomputable section

set_option autoImplicit false

open Filter
open scoped TensorProduct Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global Langlands.Global.FiniteAlgebraAdelicCoordinates

variable {B : Type} [Ring B] [Algebra ℚ B]

private theorem baseChange_hermitianTwist_apply {S : Type} [CommRing S] [Algebra ℚ S]
    (σ : AlgebraInvolution ℚ B) (h : Bˣ) (hh : σ (h : B) = h) (x : S ⊗[ℚ] B) :
    (σ.hermitianTwist h hh).baseChange S x =
      ((1 : S) ⊗ₜ[ℚ] (↑h⁻¹ : B)) * σ.baseChange S x * ((1 : S) ⊗ₜ[ℚ] (h : B)) := by
  induction x using TensorProduct.inductionOn with
  | tmul s b =>
    simp only [baseChange_tmul, hermitianTwist_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one]
  | add x y hx hy =>
    simp only [AlgebraInvolution.apply_add, hx, hy, mul_add, add_mul]

private theorem conjugation_intertwines_baseChange {S : Type} [CommRing S] [Algebra ℚ S]
    (σ : AlgebraInvolution ℚ B) (h : Bˣ) (hh : σ (h : B) = h)
    (g : (S ⊗[ℚ] B)ˣ)
    (hg : σ.baseChange S g * (g : S ⊗[ℚ] B) = (1 : S) ⊗ₜ[ℚ] (h : B))
    (x : S ⊗[ℚ] B) :
    (g : S ⊗[ℚ] B) * (σ.hermitianTwist h hh).baseChange S x * (↑g⁻¹ : S ⊗[ℚ] B) =
      σ.baseChange S ((g : S ⊗[ℚ] B) * x * (↑g⁻¹ : S ⊗[ℚ] B)) := by
  let τ := σ.baseChange S
  let d := Units.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] S ⊗[ℚ] B).toMonoidHom h
  have hd : d = τ.units g * g := Units.ext hg.symm
  have hl : (g : S ⊗[ℚ] B) * (↑d⁻¹ : S ⊗[ℚ] B) = ↑((τ.units g)⁻¹) := by
    rw [hd, mul_inv_rev, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have hr : (d : S ⊗[ℚ] B) * ↑g⁻¹ = τ g := by
    rw [hd, Units.val_mul, mul_assoc, Units.mul_inv, mul_one, units_val]
  rw [baseChange_hermitianTwist_apply]
  change (g : S ⊗[ℚ] B) * ((↑d⁻¹ : S ⊗[ℚ] B) * τ x * (d : S ⊗[ℚ] B)) * ↑g⁻¹ =
    τ ((g : S ⊗[ℚ] B) * x * ↑g⁻¹)
  calc
    _ = ((g : S ⊗[ℚ] B) * ↑d⁻¹) * τ x * ((d : S ⊗[ℚ] B) * ↑g⁻¹) := by
      simp only [mul_assoc]
    _ = _ := by
      rw [hl, hr, τ.apply_mul, τ.apply_mul, ← τ.units_val g⁻¹, τ.units_inv, mul_assoc]

private theorem conjugation_mem_order_iff {A : Type} [Ring A] (Λ : Subring A)
    (g : Aˣ) (hg : (g : A) ∈ Λ) (hgInv : (↑g⁻¹ : A) ∈ Λ) (x : A) :
    (g : A) * x * (↑g⁻¹ : A) ∈ Λ ↔ x ∈ Λ := by
  refine ⟨fun hx => ?_, fun hx => Λ.mul_mem (Λ.mul_mem hg hx) hgInv⟩
  have he : (↑g⁻¹ : A) * ((g : A) * x * ↑g⁻¹) * g = x := by
    calc
      _ = ((↑g⁻¹ : A) * g) * x * ((↑g⁻¹ : A) * g) := by simp only [mul_assoc]
      _ = x := by rw [Units.inv_mul, one_mul, mul_one]
  exact he ▸ Λ.mul_mem (Λ.mul_mem hgInv hx) hg

variable [Module.Finite ℚ B] [IsSimpleRing B]

local notation "V" => FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "Bv" v:max => (K v ⊗[ℚ] B)

/-- Local conjugation by the evaluated finite adelic hermitian factor. -/
def cofiniteHermitianTwistIntertwiner (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)
    (h : Bˣ) (hh : σ (h : B) = h) (v : V) : Bv v ≃ₐ[K v] Bv v :=
  let g := Units.map (evalTensor v).toMonoidHom (σ.cofiniteHermitianTwistFactor hσ h hh)
  MulSemiringAction.toAlgEquiv (K v) (Bv v) (ConjAct.toConjAct g)

/-- At almost every finite place the chosen conjugation intertwines the base-changed
involutions and preserves membership in the completion of a fixed rational order. -/
theorem cofiniteHermitianTwistIntertwiner_eventually (σ : AlgebraInvolution ℚ B)
    (hσ : σ.IsSecondKind) (h : Bˣ) (hh : σ (h : B) = h)
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    ∀ᶠ v : V in cofinite,
      let e := σ.cofiniteHermitianTwistIntertwiner hσ h hh v
      (∀ x, e ((σ.hermitianTwist h hh).baseChange (K v) x) = σ.baseChange (K v) (e x)) ∧
      (∀ x, e x ∈ localCompletedOrder Λ v ↔ x ∈ localCompletedOrder Λ v) := by
  obtain ⟨b, hb⟩ := exists_order_basis_span Λ hfg hspan
  let g := σ.cofiniteHermitianTwistFactor hσ h hh
  filter_upwards [σ.cofiniteHermitianTwistFactor_spec hσ h hh,
    eventuallyIntegral_evalTensor b (g : FiniteAdeles ℚ ⊗[ℚ] B),
    eventuallyIntegral_evalTensor b (↑g⁻¹ : FiniteAdeles ℚ ⊗[ℚ] B)] with v hv hv₁ hv₂
  let u := Units.map (evalTensor v).toMonoidHom g
  refine ⟨conjugation_intertwines_baseChange σ h hh u hv, ?_⟩
  exact conjugation_mem_order_iff (localCompletedOrder Λ v) u
    ((mem_localCompletedOrder hb v _).mpr hv₁) ((mem_localCompletedOrder hb v _).mpr hv₂)

end Langlands.Shimura.AlgebraInvolution
