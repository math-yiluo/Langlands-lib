import Langlands.Shimura.Unitary.UnitaryArchimedeanCoefficient
import Mathlib.Algebra.Lie.Sl2

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.UnitaryEulerPoincare

open Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : ℕ}

local notation "L" => HarrisUnitaryLieAlgebra (m + 1) Unit

/-- The matrix unit `E_{ab}` of `𝔤𝔩_{m+1}(ℂ)`. -/
def matrixUnit (a b : Fin (m + 1)) : L :=
  HarrisUnitaryLieAlgebra.mk fun _ => Matrix.single a b 1

theorem matrixUnit_mul_same (a b c : Fin (m + 1)) :
    matrixUnit a b * matrixUnit b c = matrixUnit a c := by
  apply HarrisUnitaryLieAlgebra.ext
  funext u
  change Matrix.single a b (1 : ℂ) * Matrix.single b c 1 = Matrix.single a c 1
  rw [Matrix.single_mul_single_same, one_mul]

theorem matrixUnit_mul_of_ne (a b c d : Fin (m + 1)) (h : b ≠ c) :
    matrixUnit a b * matrixUnit c d = 0 := by
  apply HarrisUnitaryLieAlgebra.ext
  funext u
  change Matrix.single a b (1 : ℂ) * Matrix.single c d 1 = 0
  simp [h]

/-- For `a ≠ b`, the elements `E_{aa} - E_{bb}`, `E_{ab}`, `E_{ba}` form an `𝔰𝔩₂`-triple. -/
theorem isSl2Triple_matrixUnit {a b : Fin (m + 1)} (hab : a ≠ b) :
    IsSl2Triple (matrixUnit a a - matrixUnit b b) (matrixUnit a b) (matrixUnit b a) where
  h_ne_zero := by
    intro h
    have h1 := congrFun (congrFun (congrFun (congrArg HarrisUnitaryLieAlgebra.matrices h) ()) a) a
    change ((Matrix.single a a (1 : ℂ) - Matrix.single b b 1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))
      a a = 0 at h1
    simp [hab.symm] at h1
  lie_e_f := by
    rw [HarrisUnitaryLieAlgebra.lie_def, matrixUnit_mul_same, matrixUnit_mul_same]
  lie_h_e_nsmul := by
    rw [HarrisUnitaryLieAlgebra.lie_def, sub_mul, mul_sub, matrixUnit_mul_same,
      matrixUnit_mul_of_ne _ _ _ _ hab.symm, matrixUnit_mul_of_ne _ _ _ _ hab.symm,
      matrixUnit_mul_same, two_nsmul]
    abel
  lie_h_f_nsmul := by
    rw [HarrisUnitaryLieAlgebra.lie_def, sub_mul, mul_sub, matrixUnit_mul_of_ne _ _ _ _ hab,
      matrixUnit_mul_same, matrixUnit_mul_same, matrixUnit_mul_of_ne _ _ _ _ hab, two_nsmul]
    abel

/-- The highest weight of a finite-dimensional representation of `𝔤𝔩_{m+1}(ℂ)` with a highest
weight vector for the upper triangular Borel subalgebra is dominant: `κ` is decreasing. -/
theorem antitone_of_isHarrisUnitaryHighestWeight {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ W) (κ : Fin (m + 1) → ℤ)
    (hξ : IsHarrisUnitaryHighestWeight ξ (fun _ => κ)) : Antitone κ := by
  obtain ⟨v, hv0, hvup, hvdiag⟩ := hξ
  rw [Fin.antitone_iff_succ_le]
  intro i
  set a : Fin (m + 1) := i.castSucc
  set b : Fin (m + 1) := i.succ
  have hab : a < b := Fin.castSucc_lt_succ
  have t := isSl2Triple_matrixUnit hab.ne
  let := LieRingModule.compLieHom W ξ
  have : LieModule ℂ L W := LieModule.compLieHom W ξ
  have hbr (x : L) (w : W) : ⁅x, w⁆ = ξ x w := rfl
  have hh : ξ (matrixUnit a a - matrixUnit b b) v = (((κ a - κ b : ℤ) : ℂ)) • v := by
    rw [hvdiag]
    · congr 1
      simp only [Fintype.univ_unit, Finset.sum_singleton]
      change ∑ k, (κ k : ℂ) * ((Matrix.single a a (1 : ℂ) - Matrix.single b b 1 :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) k k = _
      simp only [Matrix.sub_apply, Matrix.single_apply, mul_sub, Finset.sum_sub_distrib]
      simp
    · intro u r s hrs
      change ((Matrix.single a a (1 : ℂ) - Matrix.single b b 1 :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) r s = 0
      have hz (c : Fin (m + 1)) : Matrix.single c c (1 : ℂ) r s = 0 := by
        rw [Matrix.single_apply]
        split_ifs with h
        · exact absurd (h.1.symm.trans h.2) hrs
        · rfl
      rw [Matrix.sub_apply, hz, hz, sub_zero]
  have he : ξ (matrixUnit a b) v = 0 := by
    apply hvup
    intro u r s hsr
    change Matrix.single a b (1 : ℂ) r s = 0
    rw [Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact absurd hsr (not_le.mpr hab)
    · rfl
  have P : t.HasPrimitiveVectorWith v (((κ a - κ b : ℤ) : ℂ)) :=
    { ne_zero := hv0
      lie_h := by rw [hbr, hh]
      lie_e := by rw [hbr, he] }
  obtain ⟨N, hN⟩ := P.exists_nat
  have hN' : κ a - κ b = N := by exact_mod_cast hN
  change κ b ≤ κ a
  omega

end Langlands.RealReductive.UnitaryEulerPoincare
