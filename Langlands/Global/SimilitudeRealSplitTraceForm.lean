import Langlands.Global.SimilitudeRealCentralLieSplitting
import Langlands.Global.SimilitudeTraceNondegenerate
import Mathlib.LinearAlgebra.Basis.Prod

/-! # Gram determinants in the real central and special unitary coordinates -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra

variable {B K : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [Field K] [Algebra ℚ K]

/-- In a basis extended from the rationals, the restricted regular trace Gram determinant
is the scalar extension of the rational determinant. -/
theorem det_regularTraceForm_restrict_baseChange (P : Submodule ℚ B) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ P) :
    let bK := (b.baseChange K).map (Submodule.toBaseChange.toLinearEquiv K P)
    ((regularTraceForm K (K ⊗[ℚ] B)).restrict (P.baseChange K) |>.toMatrix bK).det =
      algebraMap ℚ K (((regularTraceForm ℚ B).restrict P).toMatrix b).det := by
  dsimp only
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply,
    Module.Basis.map_apply, Module.Basis.baseChange_apply, LinearMap.BilinForm.restrict_apply,
    LinearMap.domRestrict_apply,
    Submodule.toBaseChange.toLinearEquiv_apply, Submodule.coe_toBaseChange_tmul,
    regularTraceForm_apply]
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, regularTrace_one_tmul]

end Langlands.Algebra

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Algebra

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)

local notation "BR" => ℝ ⊗[ℚ] B
local notation "Z" => σ.realCentralSkew
local notation "S" => σ.rationalSpecialUnitaryLie.baseChange ℝ

/-- The regular trace pairing on the real central skew summand. -/
def realCentralSkewTraceForm : LinearMap.BilinForm ℝ Z :=
  (regularTraceForm ℝ BR).restrict Z

/-- The regular trace pairing on the real special unitary Lie summand. -/
def realSpecialUnitaryLieTraceForm : LinearMap.BilinForm ℝ S :=
  (regularTraceForm ℝ BR).restrict S

/-- The regular trace pairing on the rational special unitary Lie subspace. -/
def rationalSpecialUnitaryLieTraceForm : LinearMap.BilinForm ℚ σ.rationalSpecialUnitaryLie :=
  (regularTraceForm ℚ B).restrict σ.rationalSpecialUnitaryLie

variable [FiniteDimensional ℚ B] [IsSimpleRing B]

private theorem toMatrix_realSkewTraceForm_prod {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (bZ : Module.Basis ι ℝ Z) (bS : Module.Basis κ ℝ S) :
    σ.realSkewTraceForm.toMatrix ((bZ.prod bS).map σ.realSkewSumEquiv) =
      Matrix.fromBlocks (σ.realCentralSkewTraceForm.toMatrix bZ) 0 0
        (σ.realSpecialUnitaryLieTraceForm.toMatrix bS) := by
  let b := (bZ.prod bS).map σ.realSkewSumEquiv
  have hz (i : ι) : (b (Sum.inl i) : BR) = (bZ i : BR) := by
    change (σ.realSkewSumEquiv ((bZ.prod bS) (Sum.inl i)) : BR) = _
    rw [σ.coe_realSkewSumEquiv, bZ.prod_apply_inl_fst, bZ.prod_apply_inl_snd,
      Submodule.coe_zero, add_zero]
  have hs (i : κ) : (b (Sum.inr i) : BR) = (bS i : BR) := by
    change (σ.realSkewSumEquiv ((bZ.prod bS) (Sum.inr i)) : BR) = _
    rw [σ.coe_realSkewSumEquiv, bZ.prod_apply_inr_fst, bZ.prod_apply_inr_snd,
      Submodule.coe_zero, zero_add]
  change σ.realSkewTraceForm.toMatrix b = _
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, LinearMap.BilinForm.toMatrix_apply]
    change regularTraceForm ℝ BR (b (.inl i) : BR) (b (.inl j) : BR) =
      regularTraceForm ℝ BR (bZ i) (bZ j)
    rw [hz, hz]
  · simp only [Matrix.fromBlocks_apply₁₂, LinearMap.BilinForm.toMatrix_apply, Matrix.zero_apply]
    change regularTraceForm ℝ BR (b (.inl i) : BR) (b (.inr j) : BR) = 0
    rw [hz, hs]
    exact σ.regularTraceForm_realCentralSkew_specialUnitaryLie (bZ i).property (bS j).property
  · simp only [Matrix.fromBlocks_apply₂₁, LinearMap.BilinForm.toMatrix_apply, Matrix.zero_apply]
    change regularTraceForm ℝ BR (b (.inr i) : BR) (b (.inl j) : BR) = 0
    rw [hs, hz, (regularTraceForm_isSymm ℝ BR).eq]
    exact σ.regularTraceForm_realCentralSkew_specialUnitaryLie (bZ j).property (bS i).property
  · simp only [Matrix.fromBlocks_apply₂₂, LinearMap.BilinForm.toMatrix_apply]
    change regularTraceForm ℝ BR (b (.inr i) : BR) (b (.inr j) : BR) =
      regularTraceForm ℝ BR (bS i) (bS j)
    rw [hs, hs]

/-- In concatenated coordinates the real skew Gram determinant factors into the
central skew Gram determinant and the special unitary Gram determinant. -/
theorem det_realSkewTraceForm_prod {d e : ℕ} (bZ : Module.Basis (Fin d) ℝ Z)
    (bS : Module.Basis (Fin e) ℝ S) :
    (σ.realSkewTraceForm.toMatrix
        (((bZ.prod bS).map σ.realSkewSumEquiv).reindex finSumFinEquiv)).det =
      (σ.realCentralSkewTraceForm.toMatrix bZ).det *
        (σ.realSpecialUnitaryLieTraceForm.toMatrix bS).det := by
  let b := (bZ.prod bS).map σ.realSkewSumEquiv
  have hre : σ.realSkewTraceForm.toMatrix (b.reindex finSumFinEquiv) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (σ.realSkewTraceForm.toMatrix b) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Module.Basis.reindex_apply]
  change (σ.realSkewTraceForm.toMatrix (b.reindex finSumFinEquiv)).det = _
  rw [hre, Matrix.det_reindex_self, σ.toMatrix_realSkewTraceForm_prod,
    Matrix.det_fromBlocks_zero₁₂]

/-- Each summand of the real skew space carries a nondegenerate trace pairing. -/
theorem realSplitTraceForms_nondegenerate :
    σ.realCentralSkewTraceForm.Nondegenerate ∧ σ.realSpecialUnitaryLieTraceForm.Nondegenerate := by
  let bZ := Module.finBasis ℝ Z
  let bS := Module.finBasis ℝ S
  let b := ((bZ.prod bS).map σ.realSkewSumEquiv).reindex finSumFinEquiv
  have h := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
    σ.realSkewTraceForm_nondegenerate
  change (σ.realSkewTraceForm.toMatrix
    (((bZ.prod bS).map σ.realSkewSumEquiv).reindex finSumFinEquiv)).det ≠ 0 at h
  rw [σ.det_realSkewTraceForm_prod, mul_ne_zero_iff] at h
  exact ⟨(LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bZ).mpr h.1,
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bS).mpr h.2⟩

/-- The rational special unitary trace pairing is nondegenerate. -/
theorem rationalSpecialUnitaryLieTraceForm_nondegenerate :
    σ.rationalSpecialUnitaryLieTraceForm.Nondegenerate := by
  let b := Module.finBasis ℚ σ.rationalSpecialUnitaryLie
  let bR := (b.baseChange ℝ).map
    (Submodule.toBaseChange.toLinearEquiv ℝ σ.rationalSpecialUnitaryLie)
  have h := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bR).mp
    σ.realSplitTraceForms_nondegenerate.2
  have he : (σ.realSpecialUnitaryLieTraceForm.toMatrix bR).det =
      algebraMap ℚ ℝ (σ.rationalSpecialUnitaryLieTraceForm.toMatrix b).det :=
    det_regularTraceForm_restrict_baseChange σ.rationalSpecialUnitaryLie b
  apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mpr
  intro hz
  exact h (by rw [he, hz, map_zero])

end Langlands.Shimura.AlgebraInvolution
