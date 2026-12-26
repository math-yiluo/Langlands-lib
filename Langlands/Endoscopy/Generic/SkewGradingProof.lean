import Langlands.Endoscopy.Generic.SkewGrading
import Langlands.Endoscopy.Generic.SkewTripleProof
import Langlands.Endoscopy.Generic.Sl2WeightsProof
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Raising on the defining and skew adjoint spaces -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Matrix Module
namespace SkewGrading
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F : Type} [Field F] [CharZero F] {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem lift (b x h f : Matrix ι ι F) (hx : IsNilpotent x)
    (hs : xᵀ * b + b * x = 0) (hh : hᵀ * b + b * h = 0) (hf : fᵀ * b + b * f = 0)
    (hxf : x * f - f * x = h) (hhx : h * x - x * h = (2 : F) • x)
    (hhf : h * f - f * h = -((2 : F) • f)) (j : ℤ) (hj : 0 < j) (z : Matrix ι ι F)
    (hz : zᵀ * b + b * z = 0) (hw : h * z - z * h = (j : F) • z) :
    ∃ y : Matrix ι ι F, yᵀ * b + b * y = 0 ∧
      h * y - y * h = ((j - 2 : ℤ) : F) • y ∧ x * y - y * x = z := by
  let A := skewAdjointMatricesLieSubalgebra b
  have mem (a : Matrix ι ι F) : a ∈ A ↔ aᵀ * b + b * a = 0 := by
    simp only [A, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    change aᵀ * b = b * (-a) ↔ _
    rw [mul_neg, eq_neg_iff_add_eq_zero]
  let X : A := ⟨x,(mem _).mpr hs⟩
  let H : A := ⟨h,(mem _).mpr hh⟩
  let L : A := ⟨f,(mem _).mpr hf⟩
  let Z : A := ⟨z,(mem _).mpr hz⟩
  let D := LieAlgebra.ad F A
  have hn : IsNilpotent (D X) :=
    A.isNilpotent_ad_of_isNilpotent_ad (LieAlgebra.ad_nilpotent_of_nilpotent hx)
  have h₁ : D X * D L - D L * D X = D H := by
    rw [← Ring.lie_def, ← D.map_lie, show ⁅X,L⁆ = H from Subtype.ext hxf]
  have h₂ : D H * D X - D X * D H = (2 : F) • D X := by
    rw [← Ring.lie_def, ← D.map_lie, show ⁅H,X⁆ = (2 : F) • X from Subtype.ext hhx, map_smul]
  have h₃ : D H * D L - D L * D H = -((2 : F) • D L) := by
    rw [← Ring.lie_def, ← D.map_lie, show ⁅H,L⁆ = -((2 : F) • L) from Subtype.ext hhf,
      map_neg, map_smul]
  have hm := (sl2Weights (D X) (D H) (D L) hn h₁ h₂ h₃).2.2.2 (j - 2) (by omega)
  simp only [sub_add_cancel] at hm
  have hz' : Z ∈ (D H).eigenspace (j : F) := Module.End.mem_eigenspace_iff.mpr (Subtype.ext hw)
  rw [← hm] at hz'
  obtain ⟨Y,hY,heq⟩ := hz'
  exact ⟨Y.val,(mem _).mp Y.property, congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hY),
    congrArg Subtype.val heq⟩

omit [DecidableEq ι] in
private theorem orthogonal (b h : Matrix ι ι F) (hh : hᵀ * b + b * h = 0)
    (i j : ℤ) (hij : i + j ≠ 0) (u v : ι → F) (hu : h *ᵥ u = (i : F) • u)
    (hv : h *ᵥ v = (j : F) • v) : u ⬝ᵥ b *ᵥ v = 0 := by
  have hs := congrArg (fun a : Matrix ι ι F => u ⬝ᵥ a *ᵥ v) hh
  simp only [add_mulVec, dotProduct_add, zero_mulVec, dotProduct_zero, ← mulVec_mulVec] at hs
  rw [dotProduct_transpose_mulVec, hu, hv, mulVec_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (b *ᵥ v), ← add_smul, ← Int.cast_add, smul_eq_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_left (Int.cast_ne_zero.mpr hij)

end SkewGrading

/-- Use a single skew triple for the natural grading and the positive
adjoint weight lift. -/
theorem skewGrading : SkewGradingStatement := by
  intro F _ _ ι _ _ b x hb hs hx hsk
  let σ := (Matrix.transposeLinearEquiv ι ι F F).toLinearMap
  let tr := Matrix.traceLinearMap ι F F
  have htr (a : Matrix ι ι F) (h : ∀ c : Matrix ι ι F, tr (a * c) = 0) : a = 0 := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro c
    rw [zero_mul, Matrix.trace_zero]
    exact h c
  obtain ⟨h,f,hh,hf,_,hxf,hhx,hhf⟩ := skewTriple b σ tr hb Matrix.transpose_mul
    Matrix.transpose_transpose hs Matrix.trace_mul_comm
    (fun _ u => (Matrix.isNilpotent_trace_of_isNilpotent u).eq_zero) htr x hx hsk
  let L : Matrix ι ι F ≃ₐ[F] Module.End F (ι → F) := Matrix.toLinAlgEquiv'
  have h₁ : L x * L f - L f * L x = L h := by rw [← map_mul, ← map_mul, ← map_sub, hxf]
  have h₂ : L h * L x - L x * L h = (2 : F) • L x := by
    rw [← map_mul, ← map_mul, ← map_sub, hhx, map_smul]
  have h₃ : L h * L f - L f * L h = -((2 : F) • L f) := by
    rw [← map_mul, ← map_mul, ← map_sub, hhf, map_neg, map_smul]
  obtain ⟨ht,hi,_⟩ := sl2Weights (L x) (L h) (L f) (hx.map L) h₁ h₂ h₃
  refine ⟨h,hh,hhx,ht,hi,fun i _ hu => Sl2Weights.raise h₂ i hu,?_,
    SkewGrading.lift b x h f hx hsk hh hf hxf hhx hhf⟩
  intro i j hij u hu v hv
  exact SkewGrading.orthogonal b h hh i j hij u v (Module.End.mem_eigenspace_iff.mp hu)
    (Module.End.mem_eigenspace_iff.mp hv)

end Langlands.Endoscopy.Generic
