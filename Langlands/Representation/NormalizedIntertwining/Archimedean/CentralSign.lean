import Langlands.Representation.NormalizedIntertwining.Archimedean.Adjoint

/-!
# The central sign of an irreducible archimedean block

On the `K`-finite vectors of an irreducible block of `GL_n(F)`, `F = ℝ` or `ℂ`, the central
element `-1 ∈ K` acts by a scalar `±1`.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {n : ℕ}

namespace Block

theorem gkRep_neg_one_comm (b : Block F n) (k : Matrix.unitaryGroup (Fin n) F)
    (v : b.KFinite) : b.gkRep (-1) (b.gkRep k v) = b.gkRep k (b.gkRep (-1) v) := by
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
  congr 2
  rw [neg_one_mul, mul_neg_one]

theorem gkRep_neg_one_mul_self (b : Block F n) (v : b.KFinite) :
    b.gkRep (-1) (b.gkRep (-1) v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, neg_one_mul, neg_neg, map_one, Module.End.one_apply]

theorem gkRep_neg_one_comm_derivative (b : Block F n) (X : Matrix (Fin n) (Fin n) F)
    (v : b.KFinite) :
    b.gkRep (-1) (b.gkLie (1 ⊗ₜ X) v) = b.gkLie (1 ⊗ₜ X) (b.gkRep (-1) v) := by
  apply Subtype.ext
  funext g
  simp only [gkRep, gkLie, kFiniteRep_apply_coe, kFiniteLie_tmul, one_smul,
    kFiniteDerivative_apply_coe]
  change rightDerivative (matrixModel F n) X (v : Langlands.GeneralLinear n F → ℂ)
      (g * Unitary.toUnits (-1)) =
    rightDerivative (matrixModel F n) X
      (fun x => (v : Langlands.GeneralLinear n F → ℂ) (x * Unitary.toUnits (-1))) g
  unfold rightDerivative
  congr 2
  funext h
  have hu : Unitary.toUnits (-1 : Matrix.unitaryGroup (Fin n) F) * h =
      h * Unitary.toUnits (-1) := Units.ext (by
    change (-1 : Matrix (Fin n) (Fin n) F) * (h : Matrix (Fin n) (Fin n) F) = h * -1
    simp)
  show (v : Langlands.GeneralLinear n F → ℂ) (g * Unitary.toUnits (-1) * h) =
    (v : Langlands.GeneralLinear n F → ℂ) (g * h * Unitary.toUnits (-1))
  rw [mul_assoc, mul_assoc, hu]

theorem gkRep_neg_one_comm_gkLie (b : Block F n) (x : ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) F)
    (v : b.KFinite) : b.gkRep (-1) (b.gkLie x v) = b.gkLie x (b.gkRep (-1) v) := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    have h : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      gkRep_neg_one_comm_derivative]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- On an irreducible block, `-1 ∈ K` acts on the `K`-finite vectors by `1` or by `-1`. -/
theorem exists_centralSign (b : Block F n) (hb : b.IsIrreducibleAdmissible) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ ∀ v, b.gkRep (-1) v = c • v := by
  let W : Submodule ℂ b.KFinite := LinearMap.ker (b.gkRep (-1) - 1)
  have hW : W = ⊥ ∨ W = ⊤ := by
    refine hb.1.2 W ?_ ?_
    · intro k w hw
      simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
        sub_eq_zero] at hw ⊢
      rw [gkRep_neg_one_comm, hw]
    · intro X w hw
      simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
        sub_eq_zero] at hw ⊢
      rw [gkRep_neg_one_comm_gkLie, hw]
  rcases hW with hW | hW
  · refine ⟨-1, Or.inr rfl, fun v => ?_⟩
    have hv : b.gkRep (-1) v + v ∈ W := by
      simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, map_add,
        gkRep_neg_one_mul_self]
      abel
    rw [hW, Submodule.mem_bot] at hv
    exact (eq_neg_of_add_eq_zero_left hv).trans (neg_one_smul ℂ v).symm
  · refine ⟨1, Or.inl rfl, fun v => ?_⟩
    have hv : v ∈ W := hW ▸ Submodule.mem_top
    simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
      sub_eq_zero] at hv
    rw [hv, one_smul]

end Block

end Langlands.NormalizedIntertwining.Archimedean
