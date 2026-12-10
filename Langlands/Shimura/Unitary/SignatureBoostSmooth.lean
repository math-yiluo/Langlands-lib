import Langlands.Analysis.PositiveMatrixSquareRoot
import Langlands.Shimura.Unitary.SignatureBoostFactorization

/-!
# Smooth rectangular coordinates in split signature

Positive square roots and inversion give the smoothness of the Hermitian
matrix section and of the normalized negative frame.
-/

open Matrix
open scoped ComplexOrder ContDiff MatrixOrder Matrix.Norms.L2Operator

namespace Langlands.Shimura

noncomputable section

section MatrixOperations

variable {l m n l' m' : Type*}
  [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype l'] [DecidableEq l'] [Fintype m'] [DecidableEq m']

omit [DecidableEq l] in
private theorem bounded_matrixMul :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix l m ℂ × Matrix m n ℂ => p.1 * p.2) where
  add_left _ _ _ := Matrix.add_mul _ _ _
  smul_left _ _ _ := Matrix.smul_mul _ _ _
  add_right _ _ _ := Matrix.mul_add _ _ _
  smul_right _ _ _ := Matrix.mul_smul _ _ _
  bound := ⟨1, one_pos, fun X Y => by simpa only [one_mul] using l2_opNorm_mul X Y⟩

omit [DecidableEq l] in
/-- Matrix multiplication is smooth between the rectangular matrix spaces. -/
theorem contDiff_matrixMul :
    ContDiff ℝ ∞ (fun p : Matrix l m ℂ × Matrix m n ℂ => p.1 * p.2) :=
  bounded_matrixMul.contDiff

/-- Conjugate transpose as a real continuous linear map. -/
def matrixConjTransposeCLM : Matrix l m ℂ →L[ℝ] Matrix m l ℂ :=
  (conjTransposeLinearEquiv l m ℝ ℂ).toLinearMap.toContinuousLinearMap

omit [DecidableEq l] [DecidableEq m] in
@[simp]
theorem matrixConjTransposeCLM_apply (X : Matrix l m ℂ) :
    matrixConjTransposeCLM X = Xᴴ :=
  rfl

/-- Row and column selection as a real continuous linear map. -/
def matrixSubmatrixCLM (r : l' → l) (c : m' → m) :
    Matrix l m ℂ →L[ℝ] Matrix l' m' ℂ :=
  ({ toFun := fun X => X.submatrix r c
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Matrix l m ℂ →ₗ[ℝ] Matrix l' m' ℂ).toContinuousLinearMap

omit [DecidableEq l] [DecidableEq m] [Fintype l'] [DecidableEq l']
  [Fintype m'] [DecidableEq m'] in
@[simp]
theorem matrixSubmatrixCLM_apply (r : l' → l) (c : m' → m) (X : Matrix l m ℂ) :
    matrixSubmatrixCLM r c X = X.submatrix r c :=
  rfl

end MatrixOperations

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

local notation "Cross" => Matrix α β ℂ
local notation "Pos" => Matrix α α ℂ
local notation "Neg" => Matrix β β ℂ
local notation "Full" => Matrix (α ⊕ β) (α ⊕ β) ℂ

private def fromBlocksCLM :
    (Pos × Cross) × (Matrix β α ℂ × Neg) →L[ℝ] Full :=
  ({ toFun := fun p => fromBlocks p.1.1 p.1.2 p.2.1 p.2.2
     map_add' := fun x y => (fromBlocks_add x.1.1 x.1.2 x.2.1 x.2.2
       y.1.1 y.1.2 y.2.1 y.2.2).symm
     map_smul' := fun c x => (fromBlocks_smul c x.1.1 x.1.2 x.2.1 x.2.2).symm } :
    (Pos × Cross) × (Matrix β α ℂ × Neg) →ₗ[ℝ] Full).toContinuousLinearMap

theorem contDiff_signatureBoostLower :
    ContDiff ℝ ∞ (signatureBoostLower : Cross → Neg) := by
  rw [contDiff_iff_contDiffAt]
  intro B
  let F : Cross → Neg := fun C => 1 + Cᴴ * C
  have hc : ContDiff ℝ ∞ (fun C : Cross => Cᴴ) :=
    (matrixConjTransposeCLM : Cross →L[ℝ] Matrix β α ℂ).contDiff
  have hF : ContDiff ℝ ∞ F :=
    contDiff_const.add (contDiff_matrixMul.comp₂ hc contDiff_id)
  have hpos : ∀ C : Cross, (F C).PosDef :=
    fun C => PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self C)
  have h := (contDiffWithinAt_matrixSqrt (hpos B)).comp B hF.contDiffWithinAt
    (fun C _ => (hpos C).posSemidef.nonneg : Set.MapsTo F Set.univ {X : Neg | 0 ≤ X})
  exact h.contDiffAt Filter.univ_mem

private theorem contDiffAt_matrixInverse {d : Neg} (hd : IsUnit d) :
    ContDiffAt ℝ ∞ (fun X : Neg => X⁻¹) d := by
  obtain ⟨u, rfl⟩ := hd
  simp only [nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℂ u).restrict_scalars ℝ

theorem contDiff_signatureBoostUpper :
    ContDiff ℝ ∞ (signatureBoostUpper : Cross → Pos) := by
  rw [contDiff_iff_contDiffAt]
  intro B
  let F := fun C : Cross => 1 + signatureBoostLower C
  have hF : ContDiff ℝ ∞ F := contDiff_const.add contDiff_signatureBoostLower
  have hInv : ContDiffAt ℝ ∞ (fun C : Cross => (F C)⁻¹) B :=
    (contDiffAt_matrixInverse (PosDef.one.add (signatureBoostLower_posDef B)).isUnit).fun_comp B
      hF.contDiffAt
  have hMul : ContDiffAt ℝ ∞ (fun C : Cross => C * (F C)⁻¹) B :=
    contDiff_matrixMul.contDiffAt.comp₂ contDiffAt_id hInv
  have hc : ContDiffAt ℝ ∞ (fun C : Cross => Cᴴ) B :=
    (matrixConjTransposeCLM : Cross →L[ℝ] Matrix β α ℂ).contDiff.contDiffAt
  exact contDiffAt_const.add (contDiff_matrixMul.contDiffAt.comp₂ hMul hc)

theorem contDiff_signatureBoostMatrix :
    ContDiff ℝ ∞ (signatureBoostMatrix : Cross → Full) := by
  let L : (Pos × Cross) × (Matrix β α ℂ × Neg) →L[ℝ] Full := fromBlocksCLM
  have hc : ContDiff ℝ ∞ (fun C : Cross => Cᴴ) :=
    (matrixConjTransposeCLM : Cross →L[ℝ] Matrix β α ℂ).contDiff
  exact L.contDiff.comp
    ((contDiff_signatureBoostUpper.prodMk contDiff_id).prodMk
      (hc.prodMk contDiff_signatureBoostLower))

omit [Fintype α] [DecidableEq α] in
theorem contDiffAt_signatureFrameUnitary {d : Neg} (hd : IsUnit d) :
    ContDiffAt ℝ ∞ signatureFrameUnitary d := by
  let F : Neg → Neg := fun X => X * Xᴴ
  have hF : ContDiff ℝ ∞ F :=
    contDiff_matrixMul.comp (contDiff_id.prodMk matrixConjTransposeCLM.contDiff)
  have hpos : (F d).PosDef :=
    ((hd.mul ((isUnit_conjTranspose d).mpr hd)).isStrictlyPositive
      (posSemidef_self_mul_conjTranspose d).nonneg).posDef
  have h := (contDiffWithinAt_matrixSqrt hpos).comp d hF.contDiffWithinAt
    (fun X _ => (posSemidef_self_mul_conjTranspose X).nonneg :
      Set.MapsTo F Set.univ {X : Neg | 0 ≤ X})
  have hs : ContDiffAt ℝ ∞ (fun X => CFC.sqrt (F X)) d := h.contDiffAt Filter.univ_mem
  have hu : IsUnit (CFC.sqrt (F d)) :=
    CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hpos.isStrictlyPositive
  have hInv := (contDiffAt_matrixInverse hu).fun_comp d hs
  exact hInv.mul contDiffAt_id

theorem contDiffAt_signatureBoostCoordinate {g : Full} (hg : IsUnit g.toBlocks₂₂) :
    ContDiffAt ℝ ∞ signatureBoostCoordinate g := by
  let b : Full →L[ℝ] Cross := matrixSubmatrixCLM Sum.inl Sum.inr
  let d : Full →L[ℝ] Neg := matrixSubmatrixCLM Sum.inr Sum.inr
  have hv := (contDiffAt_signatureFrameUnitary hg).comp g d.contDiff.contDiffAt
  exact contDiff_matrixMul.contDiffAt.comp g (b.contDiff.contDiffAt.prodMk
    (matrixConjTransposeCLM.contDiff.contDiffAt.comp g hv))

end

end Langlands.Shimura
