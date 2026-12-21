import Langlands.Endoscopy.Classification.LocalPlane
import Langlands.Endoscopy.Parameter.ParityMatrix
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic

/-! # A mixed parameter of standard degree four for split SO₅ -/

noncomputable section
namespace Langlands.Endoscopy.Classification.Index
open Parameter Parameter.LocalKind Matrix

universe u

namespace TwoPlanes

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

def blocks (A B : M) : Matrix (Fin 4) (Fin 4) ℂ :=
  reindexAlgEquiv ℂ ℂ finSumFinEquiv (fromBlocks A 0 0 B)

lemma blocks_mul (A B C D : M) : blocks (A * C) (B * D) = blocks A B * blocks C D := by
  simp [blocks, fromBlocks_multiply]

lemma blocks_one : blocks 1 1 = 1 := by rw [blocks, fromBlocks_one, map_one]

lemma blocks_det (A B : M) : (blocks A B).det = A.det * B.det := by
  rw [blocks, det_reindexAlgEquiv, det_fromBlocks_zero₂₁]

lemma blocks_transpose (A B : M) : (blocks A B)ᵀ = blocks Aᵀ Bᵀ := by
  change reindexAlgEquiv ℂ ℂ finSumFinEquiv (fromBlocks A 0 0 B)ᵀ = _
  rw [fromBlocks_transpose, transpose_zero]
  rfl

/-- The two standard actions on complementary planes. -/
def action : SL₂ × SL₂ →* SpecialLinearGroup (Fin 4) ℂ where
  toFun z := ⟨blocks z.1.val z.2.val, by rw [blocks_det, z.1.prop, z.2.prop, one_mul]⟩
  map_one' := Subtype.ext blocks_one
  map_mul' _ _ := Subtype.ext (blocks_mul _ _ _ _)

def J : SL₂ := ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩

lemma invariant (g : SL₂) : g.valᵀ * J.val * g.val = J.val := by
  have h := g.prop
  rw [det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> first | (ring1) | linear_combination h | linear_combination -h

lemma skew : (blocks J.val J.val)ᵀ = -blocks J.val J.val := by
  have h : J.valᵀ = -J.val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J]
  rw [blocks_transpose, h, blocks, blocks, ← map_neg, fromBlocks_neg]
  simp

end TwoPlanes
open TwoPlanes
variable (W : Type u) [Group W] [TopologicalSpace W]

set_option maxHeartbeats 500000 in
/-- The Weil group acts trivially and each special linear group acts on its own plane. -/
def mixedPlaneRep : ARep nonarchimedean W 4 := by
  let ρ : AHom nonarchimedean W 4 := SpecialLinearGroup.toGL.comp
    (action.comp ((planeFactor W false).prod (planeFactor W true)))
  have he : aWeil ρ = fun _ => 1 := by
    funext w
    exact map_one (SpecialLinearGroup.toGL.comp action)
  refine ⟨ρ, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [he]
    intro w
    rw [Units.val_one, Matrix.toLin'_one]
    exact Module.End.isSemisimple_id
  · rw [he]
    exact continuous_const
  · intro i j
    let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
    change ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ, ∀ d a : SL₂,
      fromBlocks d.val 0 0 a.val (e.symm i) (e.symm j) = MvPolynomial.eval (jointEntries d a) p
    cases e.symm i with
    | inl k =>
      cases e.symm j with
      | inl l => exact ⟨MvPolynomial.X (false,k,l), by intro d a; rw [MvPolynomial.eval_X]; rfl⟩
      | inr l => exact ⟨0, by intro d a; rw [map_zero]; rfl⟩
    | inr k =>
      cases e.symm j with
      | inl l => exact ⟨0, by intro d a; rw [map_zero]; rfl⟩
      | inr l => exact ⟨MvPolynomial.X (true,k,l), by intro d a; rw [MvPolynomial.eval_X]; rfl⟩
  · rw [he, BoundedOnWeil, Set.range_const, closure_singleton]
    exact isCompact_singleton

/-- The sum of the Deligne plane and the Arthur plane, viewed in the symplectic dual. -/
def mixedPlane : (oddSO 2 : Index (Quadratic W)).Param := by
  refine ⟨aClassOf (mixedPlaneRep W), mixedPlaneRep W, rfl, ?_⟩
  change ForOddSO 2 (mixedPlaneRep W).val
  refine ⟨(parityMatrix _ _ _ _ _).mpr ⟨Or.inr rfl, SpecialLinearGroup.toGL (action (J,J)), ?_, ?_⟩, ?_⟩
  · intro z
    let d := planeFactor W false z
    let a := planeFactor W true z
    change (blocks d.val a.val)ᵀ * blocks J.val J.val * blocks d.val a.val = blocks J.val J.val
    rw [blocks_transpose, ← blocks_mul, ← blocks_mul, invariant, invariant]
  · simp only [ConjugationData.untwisted, map_one, Units.val_one, mul_one, neg_smul, one_smul]
    exact skew
  · ext z : 1
    exact SpecialLinearGroup.coeToGL_det (action (planeFactor W false z, planeFactor W true z))

namespace TwoPlanes

def unipotent : SL₂ := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩

lemma detects (d a : SL₂) (h : SpecialLinearGroup.toGL (action (d,a)) = 1) :
    d.val = 1 ∧ a.val = 1 := by
  have e : blocks d.val a.val = blocks 1 1 :=
    (congrArg Units.val h).trans blocks_one.symm
  have f := (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := 2) (n := 2))).injective e
  exact ⟨(fromBlocks_inj.mp f).1, (fromBlocks_inj.mp f).2.2.2⟩

lemma moves : unipotent.val ≠ 1 := by
  intro h
  have e := congrArg (fun z : M => z 0 1) h
  norm_num [unipotent, Matrix.one_apply] at e

variable {W} in
lemma trivial_of_class {ρ : ARep nonarchimedean W 4}
    (h : aClassOf ρ = aClassOf (mixedPlaneRep W))
    (z : ASource nonarchimedean W) (hz : ρ.val z = 1) :
    (planeFactor W false z).val = 1 ∧ (planeFactor W true z).val = 1 := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  have eq := hg z
  change g * ρ.val z = (mixedPlaneRep W).val z * g at eq
  rw [hz, mul_one] at eq
  exact detects _ _ (mul_right_cancel (eq.symm.trans (one_mul g).symm))

end TwoPlanes

/-- The last special linear factor acts nontrivially in every representative. -/
theorem mixedPlane_not_tempered : ¬ (oddSO 2).Tempered (mixedPlane W) := by
  rintro ⟨ρ, h, ht⟩
  exact moves (trivial_of_class (W := W) (ρ := ρ) h (1, unipotent) (ht _)).2

/-- A swap from the tempered range would kill the first special linear factor. -/
theorem mixedPlane_not_coTempered : ¬ (oddSO 2).CoTempered (mixedPlane W) := by
  rintro ⟨φ, ⟨ρ, h, ht⟩, hs⟩
  rw [← h] at hs
  exact moves (trivial_of_class (W := W) (ρ := swapRep ρ) hs
    ((1, unipotent), 1) (ht unipotent)).1

end Langlands.Endoscopy.Classification.Index
