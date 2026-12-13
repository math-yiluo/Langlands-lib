import Langlands.Algebra.Sl2InvariantFormCoordinates
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # The adjoint characteristic polynomial in split triple coordinates -/

noncomputable section
set_option autoImplicit false

open Module Polynomial

namespace Langlands.RealReductive

local notation "V" => (Fin 3 → ℝ)

/-- The matrix of the adjoint action of `x 0 • E + x 1 • F + x 2 • H`
in the ordered basis `E, F, H`. -/
def rankOneAdjointMatrix (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * x 2, 0, -2 * x 0; 0, -2 * x 2, 2 * x 1; -x 1, x 0, 0]

set_option maxHeartbeats 600000 in
theorem rankOneAdjointMatrix_charpoly (x : V) :
    (rankOneAdjointMatrix x).charpoly = X ^ 3 - C (4 * (x 0 * x 1 + x 2 ^ 2)) * X := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [rankOneAdjointMatrix]
  rw [show C (2 : ℝ) = 2 from map_ofNat C 2, show C (4 : ℝ) = 4 from map_ofNat C 4]
  ring

set_option maxHeartbeats 800000 in
theorem lie_eq_rankOneAdjointMatrix {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {H E F : L} (h : IsSl2Triple H E F) (x y : V) :
    ⁅x 0 • E + x 1 • F + x 2 • H, y 0 • E + y 1 • F + y 2 • H⁆ =
      let z := (rankOneAdjointMatrix x).mulVecLin y
      z 0 • E + z 1 • F + z 2 • H := by
  have hfe : ⁅F, E⁆ = -H := by rw [← lie_skew, h.lie_e_f]
  have heh : ⁅E, H⁆ = -((2 : ℝ) • E) := by rw [← lie_skew, h.lie_h_e_smul ℝ]
  have hfh : ⁅F, H⁆ = (2 : ℝ) • F := by rw [← lie_skew, h.lie_lie_smul_f ℝ, neg_neg]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h.lie_e_f, hfe,
    h.lie_h_e_smul ℝ, h.lie_lie_smul_f ℝ, heh, hfh]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, rankOneAdjointMatrix]
  module

private theorem isCompl_of_charpoly_coeff {L : Type*} [AddCommGroup L] [Module ℝ L]
    [FiniteDimensional ℝ L] (T : Module.End ℝ L) (n : ℕ)
    (h : T.charpoly.coeff n ≠ 0) (hle : n ≤ finrank ℝ (LinearMap.ker T)) :
    IsCompl (LinearMap.ker T) (LinearMap.range T) ∧ finrank ℝ (LinearMap.ker T) = n := by
  have he : LinearMap.ker T ≤ T.maxGenEigenspace 0 := by
    intro x hx
    simp only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
    exact ⟨1, by rw [pow_one]; exact hx⟩
  have hu : finrank ℝ (T.maxGenEigenspace 0) ≤ n := by
    rw [LinearMap.finrank_maxGenEigenspace_zero_eq]
    exact natTrailingDegree_le_of_ne_zero h
  have hk := Submodule.eq_of_le_of_finrank_le he (hu.trans hle)
  refine ⟨(Submodule.isCompl_iff_disjoint _ _ ?_).mpr ?_,
    le_antisymm ((Submodule.finrank_mono he).trans hu) hle⟩
  · rw [add_comm, T.finrank_range_add_finrank_ker]
  · rw [Submodule.disjoint_def]
    rintro _ hy ⟨x, rfl⟩
    have hx : x ∈ T.maxGenEigenspace 0 := by
      simp only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
      exact ⟨2, by rw [sq, Module.End.mul_apply]; exact hy⟩
    rw [← hk] at hx
    exact hx

variable {Z L : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]

/-- The transverse discriminant and the semisimplicity of eigenvalue zero
for a central summand plus a split triple off the null cone. -/
theorem rankOneAdjointMatrix_discriminant (e : (Z × V) ≃ₗ[ℝ] L) (T : Module.End ℝ L) (x : V)
    (he : ∀ (z : Z) (y : V), T (e (z,y)) = e (0, (rankOneAdjointMatrix x).mulVecLin y))
    (hx : x 0 * x 1 + x 2 ^ 2 ≠ 0) :
    IsCompl (LinearMap.ker T) (LinearMap.range T) ∧
      finrank ℝ (LinearMap.ker T) = finrank ℝ Z + 1 ∧
      T.charpoly.coeff (finrank ℝ Z + 1) = -(4 * (x 0 * x 1 + x 2 ^ 2)) := by
  have hc : e.conj ((0 : Module.End ℝ Z).prodMap (rankOneAdjointMatrix x).mulVecLin) = T := by
    apply LinearMap.ext
    intro w
    obtain ⟨⟨z, y⟩, rfl⟩ := e.surjective w
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, he]
    rfl
  have hp : T.charpoly.coeff (finrank ℝ Z + 1) = -(4 * (x 0 * x 1 + x 2 ^ 2)) := by
    rw [← hc, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap,
      LinearMap.charpoly_zero, Matrix.charpoly_mulVecLin, rankOneAdjointMatrix_charpoly,
      Nat.add_comm (finrank ℝ Z) 1, coeff_X_pow_mul]
    rw [coeff_sub, coeff_C_mul, coeff_X_one, coeff_X_pow]
    norm_num
  have hn : x ≠ 0 := fun h => hx (by simp [h])
  have hxx : (rankOneAdjointMatrix x).mulVecLin x = 0 := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      rankOneAdjointMatrix] <;> ring
  let j : Z × ℝ →ₗ[ℝ] L := e.toLinearMap.comp
    ((LinearMap.id : Z →ₗ[ℝ] Z).prodMap (LinearMap.toSpanSingleton ℝ V x))
  have hj (p : Z × ℝ) : j p ∈ LinearMap.ker T := by
    change T (e (p.1, p.2 • x)) = 0
    rw [he, map_smul, hxx, smul_zero, Prod.mk_zero_zero, map_zero]
  have hi : Function.Injective (j.codRestrict (LinearMap.ker T) hj) := by
    intro p q hpq
    have heq : (p.1, p.2 • x) = (q.1, q.2 • x) := e.injective (congrArg Subtype.val hpq)
    have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg Prod.snd heq
    exact Prod.ext h₁ (smul_left_injective ℝ hn h₂)
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod, Module.finrank_self] at hle
  have h := isCompl_of_charpoly_coeff T (finrank ℝ Z + 1) (by
    rw [hp]
    exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hx)) hle
  exact ⟨h.1, h.2, hp⟩

end Langlands.RealReductive
