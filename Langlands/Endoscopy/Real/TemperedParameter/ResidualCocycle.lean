import Langlands.Endoscopy.Real.TemperedParameter.Family
import Langlands.Endoscopy.Classical.SplitBCDualProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointParameter

/-! # Residual dual cocycles in the standard matrix coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.TemperedParameter

open Weil.Archimedean Parameter ClassicalTits GenericIntertwining ClassicalAdjoint
open scoped _root_.Matrix

/-- Matrix coordinate of a bounded section for a residual factor, before embedding
it in any larger Levi. The nontrivial action is selected by the coset of `j`. -/
structure ResidualCocycle (k : Kind) (n : ℕ) (t : Twist) where
  toFun : RealWeil → ComplexGL (ClassicalAdjoint.size k n)
  continuous : Continuous toFun
  bounded : BoundedOnWeil toFun
  dual : ∀ w, toFun w ∈ ClassicalAdjoint.group k n
  cocycle : ∀ w v, (toFun (w * v)).val = (toFun w).val *
    (if w.parity = false then (toFun v).val else twistGroup (k := k) (n := n) t (toFun v))

/-- Constant section coordinate for a split trivial residual factor. -/
def trivialCocycle (k : Kind) : ResidualCocycle k 0 .split where
  toFun _ := 1
  continuous := continuous_const
  bounded := by
    unfold BoundedOnWeil
    rw [Set.range_const, isClosed_singleton.closure_eq]
    exact isCompact_singleton
  dual _ := (ClassicalAdjoint.group k 0).one_mem
  cocycle _ _ := by simp [twistGroup]

section Split

variable {m : ℕ}

private theorem image_bc (b : SplitBC.Family) (φ : StandardParameter (.bc b m)) (w : RealWeil) :
    φ.toGL.val w = SplitBC.standard b (m+1) (φ.sectionMap.val w).left := by
  change _ * (1 : ComplexGL (SplitBC.size (SplitBC.opposite b) (m+1))) = _
  exact mul_one (SplitBC.standard b (m+1) (φ.sectionMap.val w).left)

/-- The split symplectic group's section in odd orthogonal coordinates. -/
def spCocycle (φ : StandardParameter (.bc .sp m)) : ResidualCocycle .symplectic (m+1) .split where
  toFun := φ.toGL.val
  continuous := φ.admissible.2.1
  bounded := φ.bounded
  dual w := by
    rw [image_bc]
    let g : SplitBC.dual .sp (m+1) := (φ.sectionMap.val w).left
    have hd := DFunLike.congr_fun (SplitBC.dualStatement.{0} (m+1)).2.1.2 g
    have h := (UnitaryGroup.mem_ofForm_iff _).mp g.property.1
    exact fun _ => ⟨h, congrArg Units.val hd⟩
  cocycle w v := by rw [map_mul]; split <;> rfl

/-- The split odd orthogonal group's section in symplectic coordinates. -/
def oddCocycle (φ : StandardParameter (.bc .oddSO m)) : ResidualCocycle .odd (m+1) .split where
  toFun := φ.toGL.val
  continuous := φ.admissible.2.1
  bounded := φ.bounded
  dual w := by
    rw [image_bc]
    let g : SplitBC.dual .oddSO (m+1) := (φ.sectionMap.val w).left
    have hd := DFunLike.congr_fun (SplitBC.dualStatement.{0} (m+1)).1.2 g
    have h := (UnitaryGroup.mem_ofForm_iff _).mp g.property.1
    have he : SplitBC.gram (SplitBC.opposite .oddSO) (m+1) ℂ = ClassicalAdjoint.gram .odd (m+1) := by
      ext i j
      simp [SplitBC.gram, SplitBC.opposite, ClassicalAdjoint.gram]
      rfl
    rw [he] at h
    exact fun _ => ⟨h, congrArg Units.val hd⟩
  cocycle w v := by rw [map_mul]; split <;> rfl

end Split

section Unitary

open Shimura.KottwitzDual UnitaryExtension

variable {N : ℕ}

private theorem unitaryGram_transpose :
    (unitaryGram N)ᵀ = (-1 : ℂ) ^ (N - 1) • unitaryGram N := by
  ext i j
  simp only [Matrix.transpose_apply, unitaryGram, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j.rev
  · subst i
    rw [ite_eq_left rfl, Fin.rev_rev, ite_eq_left rfl]
    have he : N - 1 = j.val + j.rev.val := by rw [Fin.val_rev]; omega
    rw [he, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  · have h' : j ≠ i.rev := fun e => h (by rw [e, Fin.rev_rev])
    simp [h, h']

/-- The inverse transpose in the unitary L-group is the pinned matrix twist. -/
theorem theta_matrix (g : ComplexGL N) :
    (theta N g).val = twistGroup (k := .linear) (n := N) .unitary g := by
  rw [theta, glTwist_one]
  change unitaryGram N * (g⁻¹).valᵀ * (unitaryGram N)ᵀ = _
  rw [unitaryGram_transpose]
  rfl

/-- The unitary section gives a crossed homomorphism on the whole real Weil group. -/
def unitaryCocycle (φ : UnitaryParameter N) : ResidualCocycle .linear N .unitary where
  toFun w := (φ.param.hom w).left
  continuous := φ.cont
  bounded := φ.bounded
  dual _ := fun hn => (hn rfl).elim
  cocycle w v := by
    rw [map_mul, SemidirectProduct.mul_left, φ.param.proj, Units.val_mul]
    have ha : action Unitary.H Unitary.jLift.index N w =
        if w.parity = false then 1 else theta N := by
      classical
      simp [action, Unitary.mem_H]
    rw [ha]
    split
    · rfl
    · rw [theta_matrix]; rfl

end Unitary

end Langlands.Endoscopy.Real.TemperedParameter
