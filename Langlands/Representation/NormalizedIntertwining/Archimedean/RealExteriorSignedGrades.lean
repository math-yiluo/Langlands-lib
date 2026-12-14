import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedSignedGrades
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealTranslationFrameDerivative

/-! # Integral grading of the exterior translation coefficient -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear LeviTensor TranslationFrame
open scoped TensorProduct Matrix.Norms.Operator _root_.Topology
open private exteriorOccurrences from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationEndpoints
open Filter
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem finite_grades {I V M : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
    [AddCommMonoid M] [Module ℂ M] (b : Module.Basis I ℂ V) (w : I → ℤ)
    (D : Module.End ℂ (M ⊗[ℂ] V)) (hb : ∀ x : M, ∀ i, D (x ⊗ₜ[ℂ] b i) = (w i : ℂ) • (x ⊗ₜ[ℂ] b i)) :
    (∃ n : ℕ, realNegativeTail D n = ⊤) ∧ (∃ m : ℕ, realGradeTail D (m+1) = ⊥) := by
  classical
  let : AddCommGroup (M ⊗[ℂ] V) := Module.addCommMonoidToAddCommGroup ℂ
  let m := ∑ i, (w i).natAbs
  have hw (i : I) : (w i).natAbs ≤ m := Finset.single_le_sum (f := fun i => (w i).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have htop (S : Submodule ℂ (M ⊗[ℂ] V)) (h : ∀ x : M, ∀ i, x ⊗ₜ[ℂ] b i ∈ S) : S = ⊤ := by
    apply eq_top_iff.mpr
    intro y hy
    clear hy
    induction y using TensorProduct.inductionOn with
    | add z t hz ht => exact S.add_mem hz ht
    | tmul x y =>
      rw [← b.sum_repr y,TensorProduct.tmul_sum]
      apply Submodule.sum_mem
      intro i _
      rw [TensorProduct.tmul_smul]
      exact S.smul_mem _ (h x i)
  constructor
  · refine ⟨m,htop _ ?_⟩
    intro x i
    let j := (w i + m).toNat
    have hi := hw i
    have hj : (j : ℤ) = w i + m := by unfold j; omega
    have hj' : (j : ℂ) = (w i : ℂ) + m := by exact_mod_cast hj
    unfold realNegativeTail realGradeTail
    apply Submodule.mem_iSup_of_mem j
    rw [Module.End.mem_eigenspace_iff,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      hb,Nat.cast_zero,add_zero,hj',add_smul]
  · refine ⟨m,eq_bot_iff.mpr ?_⟩
    unfold realGradeTail
    apply iSup_le
    intro j
    let t : ℂ := (j : ℂ) + ↑(m+1 : ℕ)
    have he : (⨆ c : ℂ, ⨆ _ : c ≠ t, D.eigenspace c) = ⊤ := by
      apply htop
      intro x i
      have hne : (w i : ℂ) ≠ t := by
        have hi := hw i
        unfold t
        exact_mod_cast (show w i ≠ (j : ℤ) + ↑(m+1 : ℕ) by omega)
      apply Submodule.mem_iSup_of_mem (w i : ℂ)
      apply Submodule.mem_iSup_of_mem hne
      exact Module.End.mem_eigenspace_iff.mpr (hb x i)
    have hd := iSupIndep_def.mp D.eigenspaces_iSupIndep t
    rw [he,disjoint_iff,inf_top_eq] at hd
    exact hd.le

variable {N : ℕ} (B : BlockShape N) (u : TranslationFrame N) (p m : ℕ)
local notation "I" => TranslationTensorIndex N p m
local notation "b" => translationTensorBasis N p m

/-- Signed occurrence count in the first block. -/
def realExteriorBlockDegree {p m : ℕ} (v : TranslationTensorIndex N p m) : ℤ :=
  ∑ i, ((∑ j, if i ∈ (v j).1.val then (1 : ℤ) else 0) -
    (∑ j, if i ∈ (v j).2.val then (1 : ℤ) else 0)) * if (B.coordinateBlock i).val = 0 then 1 else 0

theorem realExteriorBlockDegree_action (v : I) :
    u.derivative p m (realFirstProjector B) (u.chart p m (b v)) =
      (realExteriorBlockDegree B v : ℂ) • (u.chart p m (b v)) := by
  let z : Fin N → ℂ := fun i => if (B.coordinateBlock i).val = 0 then 1 else 0
  let w : ℂ := realExteriorBlockDegree B v
  let x := u.chart p m (b v)
  have hdiag (t : ℝ) : complexMatrix (expCurve ℝ (realFirstProjector B) t) = translationDiagonalFlow z t := by
    apply Units.ext
    ext i j
    rw [complexMatrix_apply,realFirstProjector,coe_expCurve,← Matrix.diagonal_smul,Matrix.exp_diagonal]
    change _ = Matrix.diagonal (fun k => Complex.exp ((t : ℂ) * z k)) i j
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,Pi.exp_def,← Real.exp_eq_exp_ℝ]
      by_cases hi : (B.coordinateBlock i).val = 0 <;> simp [z,hi,smul_eq_mul,Complex.ofReal_exp]
    · rw [Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ h,Complex.ofReal_zero]
  have hflow (t : ℝ) : u.action p m (expCurve ℝ (realFirstProjector B) t) x = Complex.exp ((t : ℂ) * w) • x := by
    unfold x
    rw [action_chart,hdiag,realSegmentTranslationTensor N p m v z t,map_smul]
    congr 3
    simp [w,z,realExteriorBlockDegree,exteriorTranslationWeight,exteriorOccurrences]
  have hs : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * w)) w 0 := by
    simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] using
      ((hasDerivAt_mul_const (x := (0 : ℂ)) w).cexp.comp_ofReal (z := (0 : ℝ)))
  have h := u.slope p m (realFirstProjector B) x
  simp only [hflow] at h
  apply tendsto_nhds_unique h
  simpa only [zero_add,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul,Complex.coe_smul] using
    (hs.smul_const x).tendsto_slope_zero

variable (π : Blocks ℝ B)
local notation "D" => realFactorAction π (u.pair p m) (realFirstProjector B)

/-- The grading on the full tensor coefficient has a finite integral range. -/
def RealExteriorSignedGradesStatement : Prop :=
  (∃ n : ℕ, realNegativeTail D n = ⊤) ∧ (∃ r : ℕ, realGradeTail D (r+1) = ⊥)

#check RealExteriorSignedGradesStatement

set_option maxHeartbeats 1300000 in
theorem realExteriorSignedGrades : RealExteriorSignedGradesStatement B u p m π := by
  refine finite_grades (M := ↥(kFiniteLeviProduct π)) ((b).map (u.chart p m))
    (realExteriorBlockDegree B) D ?_
  intro x v
  rw [Module.Basis.map_apply,realFactorAction,LinearMap.lTensor_tmul]
  change x ⊗ₜ[ℂ] u.derivative p m (realFirstProjector B) (u.chart p m (b v)) = _
  rw [realExteriorBlockDegree_action,TensorProduct.tmul_smul]

end Langlands.NormalizedIntertwining.Archimedean
