import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorSplit
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealLeviTensorInjection

/-! # Infinitesimal action on the two-block dual exterior inclusion -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.TranslationSplit
open Langlands.Archimedean Langlands.RealReductive Module HighestStep
open scoped TensorProduct Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n a b p q : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private def line (X : Mat) (t : ℝ) := 1 + (t : ℂ) • X

private theorem pull_zero (X : Mat) (x : dualWedge n p) : dualPull p (line X 0) x = x := by
  simp only [line,Complex.ofReal_zero,zero_smul,add_zero,dualPull,map_one]
  change (exteriorPower.map p (LinearMap.id (R := ℂ) (M := Fin n → ℂ))).dualMap x = _
  rw [exteriorPower.map_id]
  rfl

private def pullDerivative (p : ℕ) (X : Mat) : End ℂ (dualWedge n p) :=
  (exteriorPowerDerivation p (Matrix.toLinAlgEquiv' X)).dualMap

private theorem weak_pull (X : Mat) (x : dualWedge n p) (ℓ : Dual ℂ (dualWedge n p)) :
    HasDerivAt (fun t => ℓ (dualPull p (line X t) x)) (ℓ (pullDerivative p X x)) 0 := by
  let w := (Module.evalEquiv ℂ (Wedge n p)).symm ℓ
  have he (y : dualWedge n p) : ℓ y = y w :=
    (LinearMap.congr_fun ((Module.evalEquiv ℂ (Wedge n p)).apply_symm_apply ℓ) y).symm
  simp only [he]
  refine hasDerivAt_exteriorPower_map p (fun t => Matrix.toLinAlgEquiv' (line X t))
    (Matrix.toLinAlgEquiv' X) ?_ ?_ w x
  · simp [line]
  · intro y f
    simp only [line,map_add,map_smul,map_one,LinearMap.add_apply,LinearMap.smul_apply,
      Module.End.one_apply,smul_eq_mul]
    simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const
      (f (Matrix.toLinAlgEquiv' X y))).const_add (f y))

private theorem weak_tensor {U V : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] (x : ℝ → U) (y : ℝ → V) (u : U) (v : V)
    (hx : ∀ ℓ : Dual ℂ U, HasDerivAt (fun t => ℓ (x t)) (ℓ u) 0)
    (hy : ∀ ℓ : Dual ℂ V, HasDerivAt (fun t => ℓ (y t)) (ℓ v) 0)
    (f : Dual ℂ (U ⊗[ℂ] V)) : HasDerivAt (fun t => f (x t ⊗ₜ[ℂ] y t))
      (f (u ⊗ₜ[ℂ] y 0 + x 0 ⊗ₜ[ℂ] v)) 0 := by
  let b := Module.finBasis ℂ U
  let m := fun i => f.comp (TensorProduct.mk ℂ U V (b i))
  have he (s : U) (t : V) : f (s ⊗ₜ[ℂ] t) = ∑ i, b.coord i s * m i t := by
    conv_lhs => rw [← b.sum_repr s,TensorProduct.sum_tmul,map_sum]
    simp only [m,LinearMap.comp_apply,TensorProduct.mk_apply,Basis.coord_apply,
      ← TensorProduct.smul_tmul',map_smul,smul_eq_mul]
  simp only [map_add,he,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hx (b.coord i)).fun_mul (hy (m i))

variable (d : TranslationSplit n a b)

private theorem line_preserves (X : Mat) (hX : d.Preserves Xᵀ) (t : ℝ) : d.Preserves (line X t)ᵀ := by
  have aux {m : ℕ} (e : Fin m ↪o Fin n)
      (h : ∀ i j, Xᵀ i (e j) ≠ 0 → ∃ k, e k = i)
      (i : Fin n) (j : Fin m) (hij : (line X t)ᵀ i (e j) ≠ 0) : ∃ k, e k = i := by
    by_cases he : e j = i
    · exact ⟨j,he⟩
    apply h i j
    intro hz
    apply hij
    simp only [line,Matrix.transpose_apply,Matrix.add_apply,Matrix.one_apply_ne he,
      Matrix.smul_apply,zero_add,show X (e j) i = 0 from hz,smul_zero]
  exact ⟨aux _ hX.1,aux _ hX.2⟩

private theorem line_block (X : Mat) {m : ℕ} (e : Fin m ↪o Fin n) (t : ℝ) :
    (line X t).submatrix e e = line (X.submatrix e e) t := by
  ext i j
  simp [line,Matrix.one_apply,e.injective.eq_iff]

private theorem dualInclusion_derivative (X : Mat) (hX : d.Preserves Xᵀ)
    (Y : Matrix (Fin a) (Fin a) ℂ) (Z : Matrix (Fin b) (Fin b) ℂ)
    (hl : X.submatrix d.left d.left = Y) (hr : X.submatrix d.right d.right = Z)
    (x : dualWedge a p) (y : dualWedge b q) :
    d.dualInclusion p q (pullDerivative p Y x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] pullDerivative q Z y) =
      pullDerivative (p+q) X (d.dualInclusion p q (x ⊗ₜ[ℂ] y)) := by
  apply LinearMap.ext
  intro w
  let f := Module.Dual.eval ℂ (Wedge n (p+q)) w
  have he (t : ℝ) := d.dualInclusion_pull (line X t) (d.line_preserves X hX t)
    (line Y t) (line Z t) (by rw [line_block,hl]) (by rw [line_block,hr]) (x ⊗ₜ[ℂ] y)
  have h := weak_tensor _ _ _ _ (weak_pull Y x) (weak_pull Z y) (f.comp (d.dualInclusion p q))
  simp only [LinearMap.comp_apply,pull_zero,← TensorProduct.map_tmul,he] at h
  exact h.unique (weak_pull X _ f)

/-- Contragredient exterior action with a scalar trace twist in matrix coordinates. -/
def shiftedLie (p : ℕ) (c : ℂ) (X : Mat) : End ℂ (dualWedge n p) :=
  -pullDerivative p X + (X.trace * c) • (1 : End ℂ (dualWedge n p))

theorem shiftedLie_eq (p : ℕ) (c : ℂ) (A : (glReal n).complexLieAlgebra) :
    shiftedLie p c (realOrdinaryLieMatrix n A) = (shiftedWedgePair n p c).lieAction A := rfl

theorem dualInclusion_lie (X : Mat) (hX : d.Preserves Xᵀ)
    (Y : Matrix (Fin a) (Fin a) ℂ) (Z : Matrix (Fin b) (Fin b) ℂ)
    (hl : X.submatrix d.left d.left = Y) (hr : X.submatrix d.right d.right = Z)
    (ht : X.trace = Y.trace + Z.trace) (c : ℂ) (z : dualWedge a p ⊗[ℂ] dualWedge b q) :
    d.dualInclusion p q (leviTensorSum (shiftedLie p c Y) (shiftedLie q c Z) z) =
      shiftedLie (p+q) c X (d.dualInclusion p q z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    simp only [leviTensorSum_tmul,shiftedLie,LinearMap.add_apply,LinearMap.neg_apply,
      LinearMap.smul_apply,Module.End.one_apply,TensorProduct.add_tmul,TensorProduct.tmul_add,
      TensorProduct.neg_tmul,TensorProduct.tmul_neg,← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul,← d.dualInclusion_derivative X hX Y Z hl hr x y,
      ht,add_mul,add_smul,map_add,map_neg,map_smul]
    abel

/-- Restriction of the shifted exterior Lie action to two coordinate blocks. -/
def RealDualExteriorDerivative : Prop :=
  ∀ {n a b : ℕ} (d : TranslationSplit n a b) (p q : ℕ) (c : ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (Y : Matrix (Fin a) (Fin a) ℂ)
    (Z : Matrix (Fin b) (Fin b) ℂ), d.Preserves Xᵀ →
    X.submatrix d.left d.left = Y → X.submatrix d.right d.right = Z →
    X.trace = Y.trace + Z.trace → ∀ z,
    d.dualInclusion p q (leviTensorSum (shiftedLie p c Y) (shiftedLie q c Z) z) =
      shiftedLie (p+q) c X (d.dualInclusion p q z)

theorem realDualExteriorDerivative : RealDualExteriorDerivative := by
  intro n a b d p q c X Y Z hX hl hr ht
  exact d.dualInclusion_lie X hX Y Z hl hr ht c

#check RealDualExteriorDerivative
end Langlands.NormalizedIntertwining.Archimedean.TranslationSplit
