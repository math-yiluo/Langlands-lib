import Langlands.Analysis.MultilinearBasisBounds
import Langlands.Analysis.NormingEvaluationsTaylor
import Langlands.Representation.RealReductive.SchwartzFamilyParameterDerivatives
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Smooth families in a finite sum of Harish-Chandra seminorms -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open Filter
open scoped ContDiff ENNReal NNReal Topology

open private smoothFunctionSubmodule mixedInvariantOperator coe_mixedInvariantOperator from
  Langlands.Representation.RealReductive.Schwartz

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

/-- The two derivative words and nonnegative exponent of a Harish-Chandra seminorm. -/
abbrev SchwartzSeminormIndex (R : RealReductiveGroup A G) :=
  List R.zeroGroupLieAlgebra × List R.zeroGroupLieAlgebra × {r : ℝ // 0 ≤ r}

/-- The order-zero seminorm with exponent zero. -/
def schwartzZeroIndex (R : RealReductiveGroup A G) : R.SchwartzSeminormIndex :=
  ([], [], ⟨0, le_rfl⟩)

variable (d : R.IwasawaCoordinates)

/-- A finite sum of Harish-Chandra seminorms. -/
def schwartzSeminormSum (S : Finset R.SchwartzSeminormIndex) : Seminorm ℂ (schwartzSubmodule d) :=
  ∑ i ∈ S, schwartzSeminormFamily d i

theorem schwartzSeminormSum_apply (S : Finset R.SchwartzSeminormIndex) (f : schwartzSubmodule d) :
    schwartzSeminormSum d S f = ∑ i ∈ S, schwartzSeminormFamily d i f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [schwartzSeminormSum]
  | insert i S hi ih =>
    change (∑ j ∈ insert i S, schwartzSeminormFamily d j) f = _
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply]
    exact congrArg (schwartzSeminormFamily d i f + ·) ih

theorem schwartzSeminorm_le_sum {S : Finset R.SchwartzSeminormIndex} {i : R.SchwartzSeminormIndex}
    (hi : i ∈ S) (f : schwartzSubmodule d) :
    schwartzSeminormFamily d i f ≤ schwartzSeminormSum d S f := by
  rw [schwartzSeminormSum_apply]
  exact Finset.single_le_sum (f := fun j => schwartzSeminormFamily d j f)
    (fun j _ => apply_nonneg (schwartzSeminormFamily d j) f) hi

/-- The norm on Schwartz functions from a finite sum containing the order-zero seminorm. -/
private abbrev schwartzFiniteNormedAddCommGroup (S : Finset R.SchwartzSeminormIndex)
    (hS : R.schwartzZeroIndex ∈ S) : NormedAddCommGroup (schwartzSubmodule d) :=
  AddGroupNorm.toNormedAddCommGroup
    { toAddGroupSeminorm := (schwartzSeminormSum d S).toAddGroupSeminorm
      eq_zero_of_map_eq_zero' := by
        intro f hf
        have hle := schwartzSeminorm_le_sum d hS f
        change schwartzSeminormSum d S f = 0 at hf
        rw [hf] at hle
        apply Subtype.ext
        funext g
        apply norm_eq_zero.mp
        have hb := HarishChandraSchwartz.norm_le_of_nu
          (fun g : R.zeroGroup => sphericalXi_pos d (g : G))
          (fun g : R.zeroGroup => R.cartanLength_nonneg (g : G))
          (f := f.val) (r := 0)
          ((mem_schwartzSubmodule_iff.mp f.2).2 [] [] 0 le_rfl).ne g
        change (HarishChandraSchwartz.nu _ _ 0 f.val).toReal ≤ 0 at hle
        rw [le_antisymm hle ENNReal.toReal_nonneg, zero_mul] at hb
        exact le_antisymm hb (norm_nonneg _) }

/-- Real scalar multiplication for the finite-sum Schwartz norm. -/
private abbrev schwartzFiniteNormedSpace (S : Finset R.SchwartzSeminormIndex)
    (hS : R.schwartzZeroIndex ∈ S) :
    letI := schwartzFiniteNormedAddCommGroup d S hS
    NormedSpace ℝ (schwartzSubmodule d) := by
  letI := schwartzFiniteNormedAddCommGroup d S hS
  exact
    { toModule := inferInstance
      norm_smul_le := fun c f => by
        change schwartzSeminormSum d S ((c : ℂ) • f) ≤ ‖c‖ * schwartzSeminormSum d S f
        rw [map_smul_eq_mul, Complex.norm_real] }

private def schwartzWeight (i : R.SchwartzSeminormIndex) (g : R.zeroGroup) : ℝ≥0∞ :=
  HarishChandraSchwartz.weight (fun y : R.zeroGroup => sphericalXi d (y : G))
    (fun y : R.zeroGroup => R.cartanLength (y : G)) i.2.2.val g

private def schwartzWeightedEvalLinear (i : R.SchwartzSeminormIndex)
    (g : R.zeroGroup) : schwartzSubmodule d →ₗ[ℝ] ℂ :=
  let S : schwartzSubmodule d →ₗ[ℂ] smoothFunctionSubmodule R :=
    (schwartzSubmodule d).inclusion fun _ hf => hf.1
  let L := (mixedInvariantOperator R i.1 i.2.1).comp S
  (schwartzWeight d i g).toReal •
    ((LinearMap.proj g).comp ((smoothFunctionSubmodule R).subtype.comp L)).restrictScalars ℝ

private theorem schwartzWeightedEvalLinear_apply (i : R.SchwartzSeminormIndex)
    (g : R.zeroGroup) (f : schwartzSubmodule d) :
    schwartzWeightedEvalLinear d i g f = (schwartzWeight d i g).toReal •
      R.mixedInvariantDerivative i.1 i.2.1 f.val g := by
  change (schwartzWeight d i g).toReal • (mixedInvariantOperator R i.1 i.2.1
    ⟨f.val, (mem_schwartzSubmodule_iff.mp f.2).1⟩ : R.zeroGroup → ℂ) g = _
  rw [coe_mixedInvariantOperator]

private theorem norm_schwartzWeightedEvalLinear (i : R.SchwartzSeminormIndex)
    (g : R.zeroGroup) (f : schwartzSubmodule d) :
    ‖schwartzWeightedEvalLinear d i g f‖ =
      (‖R.mixedInvariantDerivative i.1 i.2.1 f.val g‖ₑ * schwartzWeight d i g).toReal := by
  rw [schwartzWeightedEvalLinear_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_mul, toReal_enorm, mul_comm]

private theorem norm_schwartzWeightedEvalLinear_le (i : R.SchwartzSeminormIndex)
    (g : R.zeroGroup) (f : schwartzSubmodule d) :
    ‖schwartzWeightedEvalLinear d i g f‖ ≤ schwartzSeminormFamily d i f := by
  rw [norm_schwartzWeightedEvalLinear]
  apply ENNReal.toReal_mono ((mem_schwartzSubmodule_iff.mp f.2).2 i.1 i.2.1 i.2.2.val i.2.2.2).ne
  exact HarishChandraSchwartz.enorm_mul_weight_le_nu _ g

private theorem schwartzSeminorm_le_of_weightedEval_le (i : R.SchwartzSeminormIndex)
    (f : schwartzSubmodule d) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ g, ‖schwartzWeightedEvalLinear d i g f‖ ≤ B) :
    schwartzSeminormFamily d i f ≤ B := by
  change (schwartzDerivativeSeminorm d i.1 i.2.1 i.2.2.val f.val).toReal ≤ B
  apply ENNReal.toReal_le_of_le_ofReal hB
  refine iSup_le fun g => ?_
  have hg := h g
  rw [norm_schwartzWeightedEvalLinear] at hg
  have hfinite : ‖R.mixedInvariantDerivative i.1 i.2.1 f.val g‖ₑ * schwartzWeight d i g ≠ ⊤ :=
    ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top
  change ‖R.mixedInvariantDerivative i.1 i.2.1 f.val g‖ₑ * schwartzWeight d i g ≤ _
  exact (ENNReal.ofReal_toReal hfinite).symm.trans_le (ENNReal.ofReal_le_ofReal hg)

/-- Schwartz functions with the norm given by a chosen finite sum of seminorms. -/
def FiniteNormSchwartz (S : Finset R.SchwartzSeminormIndex) (_ : R.schwartzZeroIndex ∈ S) : Type _ :=
  ↥(schwartzSubmodule d)

instance {S : Finset R.SchwartzSeminormIndex} (hS : R.schwartzZeroIndex ∈ S) :
    NormedAddCommGroup (FiniteNormSchwartz d S hS) :=
  schwartzFiniteNormedAddCommGroup d S hS

instance {S : Finset R.SchwartzSeminormIndex} (hS : R.schwartzZeroIndex ∈ S) :
    NormedSpace ℝ (FiniteNormSchwartz d S hS) :=
  schwartzFiniteNormedSpace d S hS

section FiniteNorm

variable {S : Finset R.SchwartzSeminormIndex} (hS : R.schwartzZeroIndex ∈ S)

def FiniteNormSchwartz.toSchwartz (f : FiniteNormSchwartz d S hS) : schwartzSubmodule d := f

theorem finiteNormSchwartz_norm_eq (f : FiniteNormSchwartz d S hS) :
    ‖f‖ = schwartzSeminormSum d S (f.toSchwartz d hS) := rfl

private def schwartzWeightedEval (i : S × R.zeroGroup) : FiniteNormSchwartz d S hS →L[ℝ] ℂ :=
  (show FiniteNormSchwartz d S hS →ₗ[ℝ] ℂ from schwartzWeightedEvalLinear d i.1.val i.2).mkContinuous
    1 fun f => by
      rw [one_mul, finiteNormSchwartz_norm_eq]
      exact (norm_schwartzWeightedEvalLinear_le d i.1.val i.2 f).trans
        (schwartzSeminorm_le_sum d i.1.2 f)

private theorem schwartzWeightedEval_norms_bound (f : FiniteNormSchwartz d S hS) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i, ‖schwartzWeightedEval d hS i f‖ ≤ B) : ‖f‖ ≤ S.card * B := by
  rw [finiteNormSchwartz_norm_eq, schwartzSeminormSum_apply, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i hi => schwartzSeminorm_le_of_weightedEval_le d i f B hB
    fun g => h (⟨i, hi⟩, g)

/-- Point evaluation is continuous for the finite-sum Schwartz norm. -/
def schwartzFiniteEval (g : R.zeroGroup) : FiniteNormSchwartz d S hS →L[ℝ] ℂ :=
  (schwartzWeight d R.schwartzZeroIndex g).toReal⁻¹ • schwartzWeightedEval d hS (⟨_, hS⟩, g)

@[simp]
theorem schwartzFiniteEval_apply (g : R.zeroGroup) (f : FiniteNormSchwartz d S hS) :
    schwartzFiniteEval d hS g f = (f.toSchwartz d hS).val g := by
  have hpos : 0 < (schwartzWeight d R.schwartzZeroIndex g).toReal := by
    simp only [schwartzWeight, schwartzZeroIndex, HarishChandraSchwartz.weight, Real.rpow_zero,
      mul_one, ENNReal.toReal_ofReal (inv_nonneg.mpr (sphericalXi_pos d (g : G)).le)]
    exact inv_pos.mpr (sphericalXi_pos d (g : G))
  change (schwartzWeight d R.schwartzZeroIndex g).toReal⁻¹ •
    schwartzWeightedEvalLinear d R.schwartzZeroIndex g (f.toSchwartz d hS) = _
  rw [schwartzWeightedEvalLinear_apply, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {u : V → R.zeroGroup → ℂ}
  (hs : ∀ (k : ℕ) (w : Fin k → V) (a : V),
    R.schwartzSpace d (fun g => iteratedFDeriv ℝ k (fun b => u b g) a w))

/-- The parameter derivative slice, valued in the finite-sum Schwartz norm. -/
def schwartzParameterSlice (k : ℕ) (w : Fin k → V) (a : V) : FiniteNormSchwartz d S hS :=
  show schwartzSubmodule d from ⟨_, hs k w a⟩

@[simp]
theorem schwartzParameterSlice_apply (k : ℕ) (w : Fin k → V) (a : V) (g : R.zeroGroup) :
    ((schwartzParameterSlice d hS hs k w a).toSchwartz d hS).val g =
      iteratedFDeriv ℝ k (fun b => u b g) a w := rfl

private def schwartzSliceMultilinear (k : ℕ) (a : V) :
    MultilinearMap ℝ (fun _ : Fin k => V) (FiniteNormSchwartz d S hS) where
  toFun w := schwartzParameterSlice d hS hs k w a
  map_update_add' w i v₁ v₂ := by
    apply Subtype.ext
    funext g
    exact (iteratedFDeriv ℝ k (fun b => u b g) a).map_update_add w i v₁ v₂
  map_update_smul' w i c v := by
    apply Subtype.ext
    funext g
    exact (iteratedFDeriv ℝ k (fun b => u b g) a).map_update_smul w i c v

variable [FiniteDimensional ℝ V]

private def schwartzSliceDerivative (k : ℕ) (w : Fin k → V) (a : V) :
    V →L[ℝ] FiniteNormSchwartz d S hS :=
  let T := (schwartzSliceMultilinear d hS hs (k + 1) a).curryLeft
  (show V →ₗ[ℝ] FiniteNormSchwartz d S hS from
    { toFun := fun v => T v w
      map_add' := fun v₁ v₂ => congrArg (fun L => L w) (T.map_add v₁ v₂)
      map_smul' := fun c v => congrArg (fun L => L w) (T.map_smul c v) }).toContinuousLinearMap

private theorem schwartzSliceDerivative_apply (k : ℕ) (w : Fin k → V) (a v : V) :
    schwartzSliceDerivative d hS hs k w a v = schwartzParameterSlice d hS hs (k + 1) (Fin.cons v w) a :=
  rfl

private theorem hasFDerivAt_weightedSlice (hu : R.IsJointlySmoothZeroGroupFamily u)
    (k : ℕ) (w : Fin k → V) (a : V) (i : S × R.zeroGroup) :
    HasFDerivAt (fun b => schwartzWeightedEval d hS i (schwartzParameterSlice d hS hs k w b))
      ((schwartzWeightedEval d hS i).comp (schwartzSliceDerivative d hS hs k w a)) a := by
  let F (b : V) := R.mixedInvariantDerivative i.1.val.1 i.1.val.2.1
    (fun g => iteratedFDeriv ℝ k (fun c => u c g) b w) i.2
  obtain ⟨hF, hderiv⟩ := parameterDerivative_mixedInvariantDerivative hu k w
    i.1.val.1 i.1.val.2.1 a i.2
  have hw (b : V) :
      schwartzWeightedEval d hS i (schwartzParameterSlice d hS hs k w b) =
        (schwartzWeight d i.1.val i.2).toReal • F b := schwartzWeightedEvalLinear_apply d _ _ _
  simp_rw [hw]
  have hL : (schwartzWeight d i.1.val i.2).toReal • fderiv ℝ F a =
      (schwartzWeightedEval d hS i).comp (schwartzSliceDerivative d hS hs k w a) := by
    ext v
    rw [smul_apply, ContinuousLinearMap.comp_apply, schwartzSliceDerivative_apply]
    rw [show fderiv ℝ F a v = _ from hderiv v]
    exact (schwartzWeightedEvalLinear_apply d i.1.val i.2
      ((schwartzParameterSlice d hS hs (k + 1) (Fin.cons v w) a).toSchwartz d hS)).symm
  rw [← hL]
  exact (show DifferentiableAt ℝ F a from hF).hasFDerivAt.const_smul
    (schwartzWeight d i.1.val i.2).toReal

variable (hloc : ∀ (k : ℕ) (w : Fin k → V) (left right : List R.zeroGroupLieAlgebra)
    (r : ℝ) (a : V), ∃ C : ℝ≥0, ∀ᶠ b in 𝓝 a,
      schwartzDerivativeSeminorm d left right r
        (fun g => iteratedFDeriv ℝ k (fun c => u c g) b w) ≤ C)

include hloc in
private theorem weightedSlice_second_uniform (k : ℕ) (w : Fin k → V) (a : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 a, ∀ (i : S × R.zeroGroup) (v : V),
      ‖schwartzWeightedEval d hS i
        (schwartzParameterSlice d hS hs (k + 2) (Fin.cons v (Fin.cons v w)) x)‖ ≤ C * ‖v‖ ^ 2 := by
  classical
  let b := Module.finBasis ℝ V
  let J := Fin (k + 2) → Fin (Module.finrank ℝ V)
  have hloc' (i : S) (j : J) := hloc (k + 2) (fun l => b (j l))
    i.val.1 i.val.2.1 i.val.2.2.val a
  choose C hC using hloc'
  let M := ∑ i : S, ∑ j : J, (C i j : ℝ)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.zero_le_coe
  obtain ⟨K, hK, hbound⟩ :=
    Langlands.Analysis.multilinear_apply_le_of_basis_apply_le (ι := Fin (k + 2)) (F := ℂ) b
  refine ⟨(K * M) * ∏ j, ‖w j‖,
    mul_nonneg (mul_nonneg hK hM) (Finset.prod_nonneg fun _ _ => norm_nonneg _), ?_⟩
  have hlocal := eventually_all.mpr fun i : S => eventually_all.mpr fun j : J => hC i j
  filter_upwards [hlocal] with x hx i v
  let T := (schwartzWeightedEval d hS i).toLinearMap.compMultilinearMap
    (schwartzSliceMultilinear d hS hs (k + 2) x)
  have htuple (j : J) : ‖T (fun l => b (j l))‖ ≤ M := by
    refine (norm_schwartzWeightedEvalLinear_le d i.1.val i.2
      ((schwartzParameterSlice d hS hs (k + 2) (fun l => b (j l)) x).toSchwartz d hS)).trans ?_
    refine (ENNReal.toReal_mono ENNReal.coe_ne_top (hx i.1 j)).trans ?_
    rw [ENNReal.coe_toReal]
    exact (Finset.single_le_sum (f := fun l => (C i.1 l : ℝ))
      (fun _ _ => NNReal.zero_le_coe) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i' => ∑ l : J, (C i' l : ℝ))
        (fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.zero_le_coe) (Finset.mem_univ i.1))
  have hv := hbound T M hM htuple (Fin.cons v (Fin.cons v w))
  rw [Fin.prod_univ_succ] at hv
  simp only [Fin.cons_zero, Fin.cons_succ] at hv
  rw [Fin.prod_univ_succ] at hv
  simp only [Fin.cons_zero, Fin.cons_succ] at hv
  exact hv.trans_eq (by ring)

include hloc in
private theorem hasFDerivAt_schwartzParameterSlice (hu : R.IsJointlySmoothZeroGroupFamily u)
    (k : ℕ) (w : Fin k → V) (a : V) :
    HasFDerivAt (schwartzParameterSlice d hS hs k w) (schwartzSliceDerivative d hS hs k w a) a := by
  refine Langlands.Analysis.hasFDerivAt_of_norming_evaluations (schwartzWeightedEval d hS)
    (schwartzWeightedEval_norms_bound d hS)
    (fun i x => hasFDerivAt_weightedSlice d hS hs hu k w x i) ?_
  obtain ⟨C, hC, hlocal⟩ := weightedSlice_second_uniform d hS hs hloc k w a
  refine ⟨C, hC, ?_⟩
  filter_upwards [hlocal] with x hx i v
  refine ⟨(schwartzWeightedEval d hS i).comp
      (schwartzSliceDerivative d hS hs (k + 1) (Fin.cons v w) x), ?_, ?_⟩
  · simp_rw [schwartzSliceDerivative_apply]
    exact hasFDerivAt_weightedSlice d hS hs hu (k + 1) (Fin.cons v w) x i
  · rw [ContinuousLinearMap.comp_apply, schwartzSliceDerivative_apply]
    exact hx i v

include hloc in
/-- Joint smoothness and local seminorm bounds make all parameter slices smooth for a
fixed finite sum of Harish-Chandra seminorms. -/
theorem contDiff_schwartzParameterSlice (hu : R.IsJointlySmoothZeroGroupFamily u)
    (k : ℕ) (w : Fin k → V) :
    ContDiff ℝ ∞ (schwartzParameterSlice d hS hs k w) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing k with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun a =>
      (hasFDerivAt_schwartzParameterSlice d hS hs hloc hu k w a).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun a => (hasFDerivAt_schwartzParameterSlice d hS hs hloc hu k w a).differentiableAt,
      by simp, fun v => ?_⟩
    simp_rw [(hasFDerivAt_schwartzParameterSlice d hS hs hloc hu k w _).fderiv,
      schwartzSliceDerivative_apply]
    exact ih (k + 1) (Fin.cons v w)

include hloc in
/-- The strong iterated derivatives of the order-zero slice are the higher slices. -/
theorem iteratedFDeriv_schwartzParameterSlice_zero (hu : R.IsJointlySmoothZeroGroupFamily u)
    (k : ℕ) (w : Fin k → V) (a : V) :
    iteratedFDeriv ℝ k (schwartzParameterSlice d hS hs 0 Fin.elim0) a w =
      schwartzParameterSlice d hS hs k w a := by
  induction k generalizing a with
  | zero =>
    rw [iteratedFDeriv_zero_apply, Subsingleton.elim w Fin.elim0]
  | succ k ih =>
    have h := (contDiff_schwartzParameterSlice d hS hs hloc hu 0 Fin.elim0).iteratedFDeriv_right
      (m := ∞) (i := k) (by simp)
    rw [(h.differentiable (by simp) a).iteratedFDeriv_succ_apply_left']
    simp_rw [ih]
    rw [(hasFDerivAt_schwartzParameterSlice d hS hs hloc hu k (Fin.tail w) a).fderiv,
      schwartzSliceDerivative_apply, Fin.cons_self_tail]

end FiniteNorm

end Langlands.RealReductive.RealReductiveGroup
