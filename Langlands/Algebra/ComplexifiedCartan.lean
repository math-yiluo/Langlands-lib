import Langlands.Algebra.LieCentralRadicalBaseChange
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Analysis.Complex.Basic

/-! # Complexification of abelian Cartan subalgebras -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct
open Langlands.Algebra.LieCentralRadical

namespace LieSubalgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The complexification of a real Lie subalgebra, embedded in the ambient complexification. -/
def complexification (H : LieSubalgebra ℝ L) : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) :=
  (baseChangeHom (K := ℂ) H.incl).range

private theorem exists_tensor_complex_parts {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : ℂ ⊗[ℝ] V) : ∃ u v : V, x = (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v := by
  induction x using TensorProduct.inductionOn with
  | tmul z x =>
    refine ⟨z.re • x, z.im • x, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    apply Complex.ext <;> simp
  | add x y hx hy =>
    obtain ⟨u, v, rfl⟩ := hx
    obtain ⟨u', v', rfl⟩ := hy
    exact ⟨u + u', v + v', by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]; abel⟩

theorem mem_complexification_iff (H : LieSubalgebra ℝ L) (x : ℂ ⊗[ℝ] L) :
    x ∈ H.complexification ↔
      ∃ u v : H, x = (1 : ℂ) ⊗ₜ[ℝ] (u : L) + Complex.I ⊗ₜ[ℝ] (v : L) := by
  rw [complexification, LieHom.mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨u, v, rfl⟩ := exists_tensor_complex_parts t
    exact ⟨u, v, by simp only [map_add, baseChangeHom_tmul, coe_incl]⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨(1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v,
      by simp only [map_add, baseChangeHom_tmul, coe_incl]⟩

/-- A real element of a Lie subalgebra, as a vector in its complexification. -/
def complexificationOfReal (H : LieSubalgebra ℝ L) : H →ₗ[ℝ] H.complexification where
  toFun x := ⟨(1 : ℂ) ⊗ₜ[ℝ] (x : L), (H.mem_complexification_iff _).2 ⟨x, 0, by simp⟩⟩
  map_add' x y := Subtype.ext (TensorProduct.tmul_add _ _ _)
  map_smul' r x := Subtype.ext (TensorProduct.tmul_smul _ _ _)

@[simp]
theorem coe_complexificationOfReal (H : LieSubalgebra ℝ L) (x : H) :
    (H.complexificationOfReal x : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (x : L) := rfl

theorem exists_add_I_smul_of_mem_complexification (H : LieSubalgebra ℝ L)
    (x : H.complexification) :
    ∃ u v : H, x = H.complexificationOfReal u + Complex.I • H.complexificationOfReal v := by
  obtain ⟨u, v, huv⟩ := (H.mem_complexification_iff _).1 x.2
  refine ⟨u, v, Subtype.ext ?_⟩
  simpa only [AddMemClass.coe_add, SetLike.val_smul, coe_complexificationOfReal,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one] using huv

private def complexCoefficient (f : ℂ →ₗ[ℝ] ℝ) : ℂ ⊗[ℝ] L →ₗ[ℝ] L :=
  (TensorProduct.lid ℝ L).toLinearMap.comp (TensorProduct.map f LinearMap.id)

private theorem complexCoefficient_tmul (f : ℂ →ₗ[ℝ] ℝ) (z : ℂ) (x : L) :
    complexCoefficient f (z ⊗ₜ[ℝ] x) = f z • x := by
  simp [complexCoefficient]

private theorem isLieAbelian_complexification {H : LieSubalgebra ℝ L} (h : IsLieAbelian H) :
    IsLieAbelian H.complexification := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  obtain ⟨u, v, hxy⟩ := (H.mem_complexification_iff _).1 x.2
  obtain ⟨z, w, hyz⟩ := (H.mem_complexification_iff _).1 y.2
  have hl (a b : H) : ⁅(a : L), (b : L)⁆ = 0 := congrArg Subtype.val (h.trivial a b)
  change ⁅(x : ℂ ⊗[ℝ] L), (y : ℂ ⊗[ℝ] L)⁆ = 0
  simp only [hxy, hyz, add_lie, lie_add, LieAlgebra.ExtendScalars.bracket_tmul, hl,
    TensorProduct.tmul_zero, add_zero]

/-- An abelian real Cartan subalgebra remains a Cartan subalgebra over `ℂ`. -/
theorem isCartanSubalgebra_complexification {H : LieSubalgebra ℝ L}
    (hH : H.IsCartanSubalgebra) (hAb : IsLieAbelian H) :
    H.complexification.IsCartanSubalgebra := by
  have : IsLieAbelian H.complexification := isLieAbelian_complexification hAb
  refine ⟨inferInstance, le_antisymm ?_ (le_normalizer _)⟩
  intro x hx
  obtain ⟨u, v, rfl⟩ := exists_tensor_complex_parts x
  rw [mem_normalizer_iff] at hx
  have hb (y : H) : ⁅u, (y : L)⁆ ∈ H ∧ ⁅v, (y : L)⁆ ∈ H := by
    have hy := hx _ (H.complexificationOfReal y).2
    obtain ⟨a, b, hab⟩ := (H.mem_complexification_iff _).1 hy
    simp only [coe_complexificationOfReal, add_lie, LieAlgebra.ExtendScalars.bracket_tmul,
      mul_one] at hab
    have hRe : ⁅u, (y : L)⁆ = (a : L) := by
      simpa only [map_add, complexCoefficient_tmul, Complex.reLm_coe, Complex.one_re,
        Complex.I_re, one_smul, zero_smul, add_zero] using
        congrArg (complexCoefficient Complex.reLm) hab
    have hIm : ⁅v, (y : L)⁆ = (b : L) := by
      simpa only [map_add, complexCoefficient_tmul, Complex.imLm_coe, Complex.one_im,
        Complex.I_im, zero_smul, one_smul, zero_add] using
        congrArg (complexCoefficient Complex.imLm) hab
    exact ⟨hRe ▸ a.2, hIm ▸ b.2⟩
  have hu : u ∈ H := hH.self_normalizing ▸
    (H.mem_normalizer_iff u).2 fun y hy => (hb ⟨y, hy⟩).1
  have hv : v ∈ H := hH.self_normalizing ▸
    (H.mem_normalizer_iff v).2 fun y hy => (hb ⟨y, hy⟩).2
  exact (H.mem_complexification_iff _).2 ⟨⟨u, hu⟩, ⟨v, hv⟩, rfl⟩

end LieSubalgebra
