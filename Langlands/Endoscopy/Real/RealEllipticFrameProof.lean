import Langlands.Endoscopy.Real.RealEllipticFrameStatement
import Langlands.Endoscopy.Real.RealEllipticTwistedInvariantProof

/-! # Orienting the paired frame by the zero-frequency plane -/

namespace Langlands.Endoscopy.Real

open scoped _root_.Matrix
open EvenOrthogonal EllipticPlanes EllipticFiltration

namespace EllipticFrame

variable {m : ℕ} {d : ℝˣ} {s : PairSigns m} {e f : Chart d s}

/-- Reindexing both axes by the opposite-axis involution preserves the determinant. -/
private theorem det_sq {Q : Mat m} (h : EllipticFiltration.Isometry Q) : Q.det ^ 2 = 1 := by
  let τ : Equiv.Perm (Index m) := Equiv.sumComm _ _
  have hinv : Q.transpose * Q.submatrix τ τ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ k, Q k i * Q k.swap j.swap = _
    rw [h]
    exact if_congr τ.injective.eq_iff rfl rfl
  rw [sq]
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_submatrix_equiv_self,
    Matrix.det_one] using congrArg Matrix.det hinv

/-- The last pair exchange comes from a real isometry of the signed space. -/
private theorem swapped_chart (E : ComplexChart e) :
    ∃ (f : Chart d s) (F : ComplexChart f), F.coord = E.coord.trans (lastSwap m) := by
  obtain ⟨J, ⟨_, hJ⟩, _⟩ := (realEllipticTwistedInvariant m d s e E).1 1
  have hreal (x : Space m ℝ) : E.mirror.val (realVector x) = realVector (J.val x) := by
    simpa only [ComplexChart.twisted, map_one, one_mul] using hJ x
  refine ⟨e.conjugate J⁻¹, ⟨E.coord.trans (lastSwap m), ?_, ?_, ?_⟩, rfl⟩
  · intro x i
    change lastSwap m (E.coord (realVector x)) i = _
    rw [← E.mirror_apply, hreal]
    exact E.real (J.val x) i
  · intro x y
    exact (cross_lastSwap _ _).trans (E.isometry x y)
  · intro x
    rw [LinearEquiv.trans_apply, E.conjugation, LinearEquiv.trans_apply]
    funext i
    cases i <;> rfl

/-- Swapping the last pair exchanges exactly the two corresponding input columns. -/
private theorem det_swapped (r : ℂ) (E : ComplexChart e) (F : ComplexChart f)
    (hF : F.coord = E.coord.trans (lastSwap m)) :
    (frame r F).det = -(frame r E).det := by
  let σ : Equiv.Perm (Index m) := Equiv.swap (.inl none) (.inr none)
  have hp (i : Index m) : (lastSwap m).symm (pairs m (Pi.single i 1)) =
      pairs m (Pi.single (σ i) 1) := by
    funext k
    rcases i with (_ | i) | (_ | i) <;> cases k <;>
      simp [lastSwap, pairs, Pi.single_apply, σ, Equiv.swap_apply_def]
  have hQ : frame r F = (frame r E).submatrix id σ := by
    ext j i
    rw [column, Matrix.submatrix_apply, id_eq, column, hF]
    exact congrArg (fun x => (changeBasis m r *ᵥ E.coord.symm x) j) (hp i)
  rw [hQ, Matrix.det_permute', show σ.sign = -1 from Equiv.Perm.sign_swap (by simp)]
  simp

end EllipticFrame

open EllipticFrame

/-- A signed chart can be oriented without changing any ordinary complex coordinate. -/
theorem realEllipticFrame : RealEllipticFrameStatement := by
  intro m d s e E r hr
  rcases sq_eq_one_iff.mp (det_sq (isometry hr E)) with h | h
  · exact ⟨e, E, fun _ _ => rfl, h⟩
  obtain ⟨f, F, hF⟩ := swapped_chart E
  refine ⟨f, F, ?_, ?_⟩
  · intro v i
    rw [hF]
    rfl
  · rw [det_swapped r E F hF, h, neg_neg]

end Langlands.Endoscopy.Real
