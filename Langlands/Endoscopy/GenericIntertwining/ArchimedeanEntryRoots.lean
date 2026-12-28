import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeightDirections
import Langlands.Representation.RealReductive.ChamberPointRootKernel

/-! # Reading restricted roots from entries of the real Lie algebra -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits ClassicalWeight
open scoped Matrix Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [RCLike K]
  [IsModuleTopology ℝ (Matrix ι ι K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix ι ι K) G} {S : ParabolicPair R}
  {n : ℕ} {κ : Kind} {L : Levi κ n} {H : Lattice n → S.splitPart}

/-- An entry which occurs in at least one matrix of the real Lie algebra. -/
def HasEntry (R : RealReductiveGroup (Matrix ι ι K) G) (i j : ι) : Prop :=
  ∃ X ∈ R.lieAlgebra, X i j ≠ 0

/-- One of the weight spaces already detects an occurring entry. The weight
may be zero. Only the specified split directions need to be diagonal. -/
theorem HasEntry.weight (S : ParabolicPair R) {i j : ι} (h : HasEntry R i j) :
    ∃ γ : Module.Dual ℝ S.splitPart, S.rootSpace γ ≠ ⊥ ∧
      ∀ A : S.splitPart, Matrix.IsDiag (A : Matrix ι ι K) →
        (A : Matrix ι ι K) i i - (A : Matrix ι ι K) j j = algebraMap ℝ K (γ A) := by
  have hspace : ∃ γ, ∃ X ∈ S.rootSpace γ, X i j ≠ 0 := by
    by_contra! hz
    obtain ⟨X, hx, hne⟩ := h
    have hker : R.lieAlgebra.toSubmodule ≤ LinearMap.ker (Matrix.entryLinearMap ℝ K i j) := by
      rw [← S.iSup_rootSpace_eq_lieAlgebra]
      exact iSup_le fun γ Y hy => LinearMap.mem_ker.mpr (hz γ Y hy)
    exact hne (LinearMap.mem_ker.mp (hker hx))
  obtain ⟨γ, X, hx, hne⟩ := hspace
  refine ⟨γ, ?_, ?_⟩
  · intro he
    rw [he, Submodule.mem_bot] at hx
    exact hne (by rw [hx]; rfl)
  intro A hd
  have he := congrArg (fun M : Matrix ι ι K => M i j) ((S.mem_rootSpace.mp hx).2 A)
  rw [Matrix.sub_apply, ← hd.diagonal_diag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diag_apply, Matrix.diag_apply, Matrix.smul_apply, Algebra.smul_def, mul_comm (X i j),
    ← sub_mul] at he
  exact mul_right_cancel₀ hne he

/-- Read each coroot outside the Levi on a single occurring entry, allowing
a positive change of scale between the root and coroot conventions. -/
theorem ReadsRoots.of_entries
    (hd : ∀ y ∈ L.splitCenter, Matrix.IsDiag (H y : Matrix ι ι K))
    (he : ∀ α ∈ positive κ n, restrict L α ≠ 0 →
      ∃ i j, HasEntry R i j ∧ ∃ r : ℝ, 0 < r ∧ ∀ y ∈ L.splitCenter,
        (H y : Matrix ι ι K) i i - (H y : Matrix ι ι K) j j =
          algebraMap ℝ K (r * (dotProduct α y : ℤ))) : ReadsRoots L H := by
  intro α hα hne
  obtain ⟨i, j, hij, r, hr, heval⟩ := he α hα hne
  obtain ⟨γ, hγ, hwt⟩ := hij.weight S
  have hc (y : Lattice n) (hy : y ∈ L.splitCenter) : γ (H y) = r * (dotProduct α y : ℤ) :=
    (algebraMap ℝ K).injective ((hwt (H y) (hd y hy)).symm.trans (heval y hy))
  refine ⟨γ, ⟨?_, hγ⟩, r, hr, hc⟩
  intro hz
  apply hne
  funext y
  change (if y ∈ L.splitCenter then dotProduct α y else 0) = 0
  split
  · rename_i hy
    have hm := (hc y hy).symm
    rw [hz, LinearMap.zero_apply] at hm
    exact_mod_cast (mul_eq_zero.mp hm).resolve_left hr.ne'
  · rfl

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
