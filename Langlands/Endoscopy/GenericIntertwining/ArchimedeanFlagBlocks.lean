import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFormGradings
import Langlands.Representation.RealReductive.ParabolicNilradicalContraction

/-! # Block conditions for diagonal parabolic pairs -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair

open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup SelfDualBlocks
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

section Eigenvector

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

private theorem commute_exp {X : A} (h : Commute P.regular X) :
    Commute (P.regularUnit : A) X := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [P.coe_regularUnit]
  exact h.exp_left

private theorem contracted_eigen {X : A} {μ : ℝ}
    (hx : P.regular * X - X * P.regular = μ • X) (hμ : μ ≤ 0)
    (hc : X ∈ contractionSpace P.regularUnit) : X = 0 := by
  by_contra hn
  apply (involutionTraceForm_self_pos R.dagger_isPositive hn).ne'
  rcases hμ.eq_or_lt with he | hl
  · rw [he, zero_smul] at hx
    exact involutionTraceForm_eq_zero_of_commute R.dagger P.dagger_units_regularUnit hc
      (commute_exp P (sub_eq_zero.mp hx))
  · have hd : R.dagger X ∈ contractionSpace P.regularUnit := by
      apply mem_contractionSpace_expUnit_of_sub_eq_smul _ (neg_pos.mpr hl)
      have he := congrArg R.dagger hx
      rw [map_sub, R.dagger.apply_mul, R.dagger.apply_mul, P.dagger_regular, map_smul] at he
      rw [neg_smul, ← he, neg_sub]
    simpa only [R.dagger.apply_apply] using
      involutionTraceForm_eq_zero_of_contraction R.dagger P.dagger_units_regularUnit hc hd

end Eigenvector

variable {N : ℕ} {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G}
  {lab lab' : Fin N → ℤ} (P : FlagPair R lab) (Q : FlagPair R lab')

local notation "Mat" => Matrix (Fin N) (Fin N) K

/-- The support criterion for intertwining the two diagonal grading elements. -/
theorem intertwine_iff (X : Mat) : Q.pair.regular * X = X * P.pair.regular ↔
    ∀ i j, lab' i ≠ lab j → X i j = 0 := by
  rw [P.regular, Q.regular]
  constructor
  · intro h i j hij
    have he := congrArg (fun A : Mat => A i j) h
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (X i j)] at he
    by_contra hn
    have h' := (algebraMap ℝ K).injective (mul_right_cancel₀ hn he)
    exact hij (by exact_mod_cast neg_injective h')
  · intro h
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases he : lab' i = lab j
    · rw [he, mul_comm]
    · rw [h i j he, zero_mul, mul_zero]

theorem commute_iff (X : Mat) : Commute P.pair.regular X ↔ IsBlockDiagonal lab X :=
  P.intertwine_iff P X

theorem ad_regular_iff (g : G) : R.ad g P.pair.regular = Q.pair.regular ↔
    ∀ i j, lab' i ≠ lab j → (R.toUnits g).val i j = 0 := by
  rw [← P.intertwine_iff Q, R.ad_apply]
  constructor
  · intro h
    rw [← h, mul_assoc _ ((R.toUnits g)⁻¹).val, Units.inv_mul, mul_one]
  · intro h
    rw [← h, mul_assoc, Units.mul_inv, mul_one]

def lift (g : G) (hg : ∀ i j, lab' i ≠ lab j → (R.toUnits g).val i j = 0) :
    SmoothModel.WeylLift P.pair Q.pair :=
  SmoothModel.Grading.lift ((P.ad_regular_iff Q g).mpr hg)

theorem lift_carries (g : G) (hg : ∀ i j, lab' i ≠ lab j → (R.toUnits g).val i j = 0) :
    (P.lift Q g hg).Carries :=
  SmoothModel.Grading.lift_carries ((P.ad_regular_iff Q g).mpr hg)

theorem mem_leviLie_iff (X : Mat) : X ∈ P.pair.leviLie ↔
    X ∈ R.lieAlgebra ∧ IsBlockDiagonal lab X := by
  rw [P.pair.mem_leviLie, ← P.commute_iff]
  exact ⟨fun h => ⟨h.1, (h.2 _ P.pair.regular_mem).symm⟩,
    fun h => ⟨h.1, fun H hH => (P.pair.regular_spec X h.1 h.2 H hH).symm⟩⟩

theorem block_of_mem_levi {g : G} (hg : g ∈ P.pair.leviSubgroup) :
    IsBlockDiagonal lab (R.toUnits g).val :=
  (P.ad_regular_iff P g).mp ((P.pair.mem_leviSubgroup.mp hg) _ P.pair.regular_mem)

theorem mem_split_iff {X : Mat} : X ∈ P.pair.splitPart ↔ X ∈ R.lieAlgebra ∧ R.dagger X = X ∧
    ∀ Y ∈ R.lieAlgebra, IsBlockDiagonal lab Y → Commute X Y := by
  simp only [SmoothModel.Grading.mem_split_iff, P.commute_iff]

theorem single_eigen (i j : Fin N) (a : K) :
    P.pair.regular * Matrix.single i j a - Matrix.single i j a * P.pair.regular =
      ((lab j : ℝ) - lab i) • Matrix.single i j a := by
  rw [P.regular]
  ext r s
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    Algebra.smul_def, map_sub, map_neg, map_neg]
  by_cases h : i = r ∧ j = s
  · rcases h with ⟨rfl,rfl⟩
    ring
  · rw [Matrix.single_apply_of_ne _ _ _ _ _ h, mul_zero, zero_mul, mul_zero, sub_zero]

private theorem commute_single (i : Fin N) :
    Commute (P.pair.regularUnit : Mat) (Matrix.single i i 1) := by
  apply commute_exp
  have h := P.single_eigen i i 1
  rw [sub_self, zero_smul] at h
  exact sub_eq_zero.mp h

omit [IsModuleTopology ℝ Mat] in
private theorem corner (X : Mat) (i j : Fin N) :
    Matrix.single i i 1 * X * Matrix.single j j 1 = Matrix.single i j (X i j) := by
  ext r s
  by_cases hs : s = j
  · subst s
    rw [Matrix.mul_single_apply_same, mul_one]
    by_cases hr : r = i
    · subst r
      rw [Matrix.single_mul_apply_same, one_mul, Matrix.single_apply_same]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hr, Matrix.single_apply_of_row_ne (Ne.symm hr)]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hs, Matrix.single_apply_of_col_ne _ _ (Ne.symm hs)]

theorem mem_contraction_iff (X : Mat) : X ∈ contractionSpace P.pair.regularUnit ↔
    ∀ i j, lab j ≤ lab i → X i j = 0 := by
  constructor
  · intro h i j hij
    have hc := mem_contractionSpace_mul_of_commute
      (mul_mem_contractionSpace_of_commute h (P.commute_single i)) (P.commute_single j)
    rw [corner] at hc
    have he := contracted_eigen P.pair (P.single_eigen i j (X i j))
      (sub_nonpos.mpr (by exact_mod_cast hij)) hc
    simpa only [Matrix.single_apply_same, Matrix.zero_apply] using congrArg (fun A : Mat => A i j) he
  · intro h
    rw [Matrix.matrix_eq_sum_single X]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    rcases le_or_gt (lab j) (lab i) with he | he
    · rw [h _ _ he, Matrix.single_zero]
      exact Submodule.zero_mem _
    · exact mem_contractionSpace_expUnit_of_sub_eq_smul (P.single_eigen i j _)
        (sub_pos.mpr (by exact_mod_cast he))

theorem mem_nilradical_iff (X : Mat) : X ∈ P.pair.nilradical ↔
    X ∈ R.lieAlgebra ∧ ∀ i j, lab j ≤ lab i → X i j = 0 := by
  rw [P.pair.nilradical_eq_lieAlgebra_inf_contractionSpace, Submodule.mem_inf,
    P.mem_contraction_iff]
  rfl

theorem mem_nilradicalSubgroup_iff (g : G) : g ∈ P.pair.nilradicalSubgroup ↔
    IsUpper lab (R.toUnits g).val ∧ IsUnitDiagonal lab (R.toUnits g).val := by
  rw [← P.pair.toUnits_mem_contractUnits_iff, P.pair.mem_contractUnits_iff_sub_one,
    P.mem_contraction_iff, and_iff_right (show R.toUnits g ∈ R.toUnits.range from ⟨g, rfl⟩)]
  simp only [Matrix.sub_apply, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hij => h i j hij.ge⟩
    rw [h _ _ hij.le, Matrix.one_apply_ne (fun e => hij.ne (congrArg lab e.symm))]
  · rintro ⟨hu, hd⟩ i j hij
    rcases hij.eq_or_lt with h | h
    · exact hd i j h.symm
    · rw [hu _ _ h, Matrix.one_apply_ne (fun e => h.ne (congrArg lab e.symm))]

theorem mem_nilradicalSubgroup_iff_shape (hl : Monotone lab) (g : G) :
    g ∈ P.pair.nilradicalSubgroup ↔ R.toUnits g ∈ (shape lab).unipotentSubgroup K := by
  rw [P.mem_nilradicalSubgroup_iff, mem_unipotentSubgroup_iff K hl]

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair
