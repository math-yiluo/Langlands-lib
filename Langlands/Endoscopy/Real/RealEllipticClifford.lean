import Langlands.Endoscopy.Real.RealEllipticExponentialStatement
import Langlands.LinearAlgebra.CliffordSpinLift
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # The Clifford spin cover in paired coordinates -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticFiltration EllipticExponential Langlands.QuadraticForm
open _root_.Matrix

namespace EllipticClifford

/-- The polar form pairs the two isotropic axes of each plane with coefficient one. -/
def quad (m : ℕ) : _root_.QuadraticForm ℂ (Space m ℂ) :=
  ∑ i : Half m, QuadraticMap.linMulLin (LinearMap.proj (.inl i)) (LinearMap.proj (.inr i))

abbrev Spin (m : ℕ) := CliffordSpinLift (quad m)

variable {m : ℕ}

theorem quad_apply (v : Space m ℂ) : quad m v = ∑ i : Half m, v (.inl i) * v (.inr i) := by
  simp [quad, QuadraticMap.linMulLin_apply]

theorem polar (x y : Space m ℂ) :
    (quad m).polarBilin x y = ∑ i : Index m, x i * y i.swap := by
  change quad m (x+y) - quad m x - quad m y = _
  simp only [quad_apply,Fintype.sum_sum_type,Pi.add_apply,Sum.swap_inl,Sum.swap_inr,
    add_mul,mul_add,Finset.sum_add_distrib]
  simp_rw [mul_comm (y (.inl _)) (x (.inr _))]
  ring

theorem polar_single (x : Space m ℂ) (i : Index m) :
    (quad m).polarBilin (Pi.single i 1) x = x i.swap := by
  rw [polar, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    simp [hj]

theorem nonsingular (m : ℕ) : (quad m).polarBilin.Nondegenerate := by
  constructor
  · intro x hx
    funext i
    have h := hx (Pi.single i.swap 1)
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
      ← QuadraticMap.polarBilin_apply_apply,polar_single] at h
    simpa using h
  · intro x hx
    funext i
    have h := hx (Pi.single i.swap 1)
    rw [polar_single] at h
    simpa using h

/-- Matrix of the complex spin action on the vector representation. -/
def vector (m : ℕ) : Spin m →* Mat m where
  toFun g := LinearMap.toMatrix' (CliffordSpinLift.vectorAction (quad m) g).toLinearMap
  map_one' := by rw [map_one]; exact LinearMap.toMatrix'_one
  map_mul' g h := by rw [map_mul]; exact LinearMap.toMatrix'_comp _ _

theorem vector_apply (g : Spin m) (x : Space m ℂ) :
    vector m g *ᵥ x = CliffordSpinLift.vectorAction (quad m) g x :=
  LinearMap.toMatrix'_mulVec _ _

theorem special (g : Spin m) : (vector m g).det = 1 := by
  change (LinearMap.toMatrix' (CliffordSpinLift.vectorAction (quad m) g).toLinearMap).det = 1
  rw [LinearMap.det_toMatrix', ← LinearEquiv.coe_det, CliffordSpinLift.det_vectorAction]
  rfl

theorem isometry (g : Spin m) : EllipticFiltration.Isometry (vector m g) := by
  have eq (x y : Space m ℂ) : (quad m).polarBilin (vector m g *ᵥ x) (vector m g *ᵥ y) =
      (quad m).polarBilin x y := by
    simp only [vector_apply,QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar,
      ← map_add,CliffordSpinLift.vectorAction_preserves]
  intro i j
  have h := eq (Pi.single i 1) (Pi.single j 1)
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one,polar,polar_single] at h
  exact h.trans (by simp [Pi.single_apply])

theorem polar_matrix {M : Mat m} (h : EllipticFiltration.Isometry M) (x y : Space m ℂ) :
    (quad m).polarBilin (M *ᵥ x) (M *ᵥ y) = (quad m).polarBilin x y := by
  have he (i j : Index m) : (quad m).polarBilin (Mᵀ i) (Mᵀ j) = if i.swap = j then 1 else 0 := by
    rw [polar]; exact h i j
  have hs (v : Space m ℂ) : M *ᵥ v = ∑ i, v i • Mᵀ i := by
    funext i
    simp [Matrix.mulVec,dotProduct, Finset.sum_apply,mul_comm]
  rw [hs,hs,polar x y]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,he]
  simp [mul_ite]
  simp only [mul_comm]
  exact add_comm _ _

theorem quad_matrix {M : Mat m} (h : EllipticFiltration.Isometry M) (x : Space m ℂ) :
    quad m (M *ᵥ x) = quad m x := by
  have he := polar_matrix h x x
  simp only [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar_self,two_smul] at he
  linear_combination he / 2

theorem covers (m : ℕ) : Covers (vector m) := by
  intro M ho hd
  let f := M.toLinearEquiv' (M.invertibleOfIsUnitDet (hd.symm ▸ isUnit_one))
  let g : (quad m).IsometryEquiv (quad m) := ⟨f,quad_matrix ho⟩
  have he : LinearMap.toMatrix' g.toLinearEquiv.toLinearMap = M := by
    change LinearMap.toMatrix' (Matrix.toLin' M) = M
    exact LinearMap.toMatrix'_toLin' _
  have hg : LinearEquiv.det g.toLinearEquiv = 1 := by
    apply Units.ext
    rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', he, hd]; rfl
  obtain ⟨s,hs⟩ := exists_cliffordSpinLift_of_isAlgClosed (quad m) (nonsingular m) g hg
  refine ⟨s,?_⟩
  change LinearMap.toMatrix' (CliffordSpinLift.vectorAction (quad m) s).toLinearMap = M
  rw [hs,he]

/-- Only the two scalar spin elements act trivially on the paired space. -/
theorem kernel (g : Spin m) : vector m g = 1 ↔
    ∃ z : rootsOfUnity 2 ℂ, CliffordSpinLift.scalar (quad m) z = g := by
  constructor
  · intro he
    obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := (quad m).polarBilin)
      ⟨fun x y => QuadraticMap.polar_comm _ _ _⟩
    refine CliffordSpinLift.exists_scalar_of_vectorAction_eq_one (quad m) b ?_ hb g ?_
    · intro i
      apply isUnit_iff_ne_zero.mpr
      intro hi
      apply LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate
        (v := b) hb (nonsingular m) i
      rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar_self,hi,smul_zero]
    · apply LinearEquiv.ext
      intro v
      rw [← vector_apply,he,Matrix.one_mulVec]
      rfl
  · rintro ⟨z,rfl⟩
    change LinearMap.toMatrix'
      (CliffordSpinLift.vectorAction (quad m) (CliffordSpinLift.scalar (quad m) z)).toLinearMap = 1
    rw [CliffordSpinLift.vectorAction_scalar]
    exact LinearMap.toMatrix'_one

end EllipticClifford
end Langlands.Endoscopy.Real
