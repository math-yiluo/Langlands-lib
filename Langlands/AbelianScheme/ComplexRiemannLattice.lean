import Langlands.AbelianScheme.ComplexRiemannStatement
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Basis.SMul

/-! # Integral Riemann lattices from rational forms -/

noncomputable section

open scoped TensorProduct

namespace Langlands.AbelianScheme

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private theorem exists_integral_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℚ V) (B : LinearMap.BilinForm ℚ V) :
    ∃ c : Module.Basis ι ℚ V, ∀ i j, ∃ z : ℤ, B (c i) (c j) = (z : ℚ) := by
  classical
  let d : ℕ := ∏ ij : ι × ι, (B (b ij.1) (b ij.2)).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => Rat.den_nz _)
  let u := Units.mk0 (d : ℚ) (by exact_mod_cast hd)
  refine ⟨b.unitsSMul (fun _ => u), ?_⟩
  intro i j
  let q := B (b i) (b j)
  obtain ⟨m, hm⟩ : q.den ∣ d :=
    Finset.dvd_prod_of_mem (fun ij : ι × ι => (B (b ij.1) (b ij.2)).den)
      (Finset.mem_univ (i, j))
  refine ⟨q.num * (m : ℤ) * (d : ℤ), ?_⟩
  simp only [Module.Basis.unitsSMul_apply, Units.smul_def,
    LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  change (d : ℚ) * ((d : ℚ) * q) = (q.num : ℚ) * (m : ℚ) * (d : ℚ)
  have he : (d : ℚ) = (q.den : ℚ) * (m : ℚ) := by exact_mod_cast hm
  calc
    (d : ℚ) * ((d : ℚ) * q) = (q * (q.den : ℚ)) * (m : ℚ) * (d : ℚ) := by
      conv_lhs => arg 2; arg 1; rw [he]
      ring
    _ = _ := by rw [Rat.mul_den_eq_num]

variable {d : ℕ}
local notation "L" => (Fin d → ℂ)

private theorem intCast_zsmul_real (a z : ℤ) : ((a • z : ℤ) : ℝ) = a • (z : ℝ) :=
  map_zsmul (Int.castAddHom ℝ) a z

/-- A real bilinear form with integral values on a full lattice supplies
its integral bilinear form by uniqueness of the integer values. -/
def ComplexRiemannForm.ofIntegralValues (Λ : Submodule ℤ L) (B : LinearMap.BilinForm ℝ L)
    (h : ∀ (x y : Λ), ∃ z : ℤ, B x y = (z : ℝ))
    (halt : B.IsAlt) (hI : ∀ x y, B (Complex.I • x) (Complex.I • y) = B x y)
    (hpos : ∀ x : L, x ≠ 0 → 0 < B x (Complex.I • x)) : ComplexRiemannForm Λ := by
  let v (x y : Λ) := (h x y).choose
  have hv (x y : Λ) : B x y = (v x y : ℝ) := (h x y).choose_spec
  refine ⟨LinearMap.mk₂ ℤ v ?_ ?_ ?_ ?_, B, hv, halt, hI, hpos⟩
  · intro x x' y
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add, ← hv (x + x') y, ← hv x y, ← hv x' y]
    exact congrArg (fun f : L →ₗ[ℝ] ℝ => f y) (B.map_add x.val x'.val)
  · intro a x y
    apply Int.cast_injective (α := ℝ)
    rw [intCast_zsmul_real, ← hv (a • x) y, ← hv x y]
    change B (a • (x : L)) y = a • B x y
    rw [map_zsmul, LinearMap.smul_apply]
  · intro x y y'
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add, ← hv x (y + y'), ← hv x y, ← hv x y']
    exact (B x).map_add y.val y'.val
  · intro a x y
    apply Int.cast_injective (α := ℝ)
    rw [intCast_zsmul_real, ← hv x (a • y), ← hv x y]
    change B x (a • (y : L)) = a • B x y
    exact map_zsmul (B x) a y.val

private theorem span_int_integral {ι : Type*} (b : Module.Basis ι ℝ L)
    (B : LinearMap.BilinForm ℝ L) (hb : ∀ i j, ∃ z : ℤ, B (b i) (b j) = (z : ℝ))
    (x y : Submodule.span ℤ (Set.range b)) : ∃ z : ℤ, B x y = (z : ℝ) := by
  refine Submodule.span_induction₂ (p := fun v w _ _ => ∃ z : ℤ, B v w = (z : ℝ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ x.property y.property
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact hb i j
  · exact fun _ _ => ⟨0, by simp⟩
  · exact fun _ _ => ⟨0, by simp⟩
  · rintro _ _ _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simp [ha, hb]⟩
  · rintro _ _ _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simp [ha, hb]⟩
  · rintro n _ _ _ _ ⟨a, ha⟩
    exact ⟨n • a, by rw [map_zsmul, LinearMap.smul_apply, ha, intCast_zsmul_real]⟩
  · rintro n _ _ _ _ ⟨a, ha⟩
    exact ⟨n • a, by rw [map_zsmul, ha, intCast_zsmul_real]⟩

variable [Module.Finite ℚ V]

/-- A full lattice in the complex coordinate space whose rational span
is the original rational subspace, with the original real form. -/
structure ComplexRiemannLattice (e : (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] L)
    (B : LinearMap.BilinForm ℚ V) where
  lattice : Submodule ℤ L
  discrete : DiscreteTopology lattice
  full : IsZLattice ℝ lattice
  rational_span : Submodule.span ℚ (lattice : Set L) =
    LinearMap.range ((e.toLinearMap.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℝ V 1))
  form : ComplexRiemannForm lattice
  real_eq (x y : ℝ ⊗[ℚ] V) : form.realForm (e x) (e y) = B.baseChange ℝ x y

/-- Clearing the denominators of the Gram matrix changes the integral
lattice inside the rational space and preserves the real bilinear form. -/
def complexRiemannLattice (e : (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] L)
    (B : LinearMap.BilinForm ℚ V) (halt : (B.baseChange ℝ).IsAlt)
    (hI : ∀ x y : L, B.baseChange ℝ (e.symm (Complex.I • x)) (e.symm (Complex.I • y)) =
      B.baseChange ℝ (e.symm x) (e.symm y))
    (hpos : ∀ x : L, x ≠ 0 → 0 < B.baseChange ℝ (e.symm x) (e.symm (Complex.I • x))) :
    ComplexRiemannLattice e B := by
  classical
  let b₀ := Module.finBasis ℚ V
  let b := (exists_integral_basis b₀ B).choose
  have hb (i j) : ∃ z : ℤ, B (b i) (b j) = (z : ℚ) :=
    (exists_integral_basis b₀ B).choose_spec i j
  let bR := (b.baseChange ℝ).map e
  let Br := (B.baseChange ℝ).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  let Λ := Submodule.span ℤ (Set.range bR)
  have hBr (i j) : ∃ z : ℤ, Br (bR i) (bR j) = (z : ℝ) := by
    obtain ⟨z, hz⟩ := hb i j
    refine ⟨z, ?_⟩
    simp [bR, Br, LinearMap.compl₁₂_apply, hz, Algebra.smul_def]
  refine ⟨Λ, inferInstance, inferInstance, ?_,
    .ofIntegralValues Λ Br (span_int_integral bR Br hBr)
      (fun x => halt.self_eq_zero (e.symm x)) hI hpos, ?_⟩
  · rw [Submodule.span_span_of_tower]
    let t := (e.toLinearMap.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℝ V 1)
    change Submodule.span ℚ (Set.range bR) = LinearMap.range t
    have hbR : Set.range bR = t '' Set.range b := by
      rw [← Set.range_comp]
      congr 1
      funext i
      simp [bR, t]
    rw [hbR, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  · intro x y
    change Br (e x) (e y) = _
    simp [Br, LinearMap.compl₁₂_apply]

end Langlands.AbelianScheme
