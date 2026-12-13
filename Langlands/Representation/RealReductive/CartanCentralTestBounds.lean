import Langlands.Representation.RealReductive.FullSliceCompactAverage
import Langlands.Representation.RealReductive.KFiniteDensityOperatorCalculus
import Langlands.Representation.RealReductive.SliceSchwartzTest
import Langlands.Representation.RealReductive.SmoothScalarCompactIntegral

/-! # Enveloping derivatives of compact Schwartz tests on the norm-one group -/

noncomputable section
set_option autoImplicit false

open Langlands.Analysis Langlands.Archimedean
open scoped Manifold ContDiff TensorProduct NNReal

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open private smooth_and_compact_mixedInvariantDerivative nu_lt_top_of_compactSupport from
  Langlands.Representation.RealReductive.SliceSchwartzTest
open private complexEnvelopingRealLeftInduction from
  Langlands.Representation.RealReductive.SmoothScalarCompactIntegral

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) (hI : R.IsInnerType)
  (d : R.IwasawaCoordinates)

local notation "S" => R.zeroReductive hI
local notation "I" => 𝓘(ℝ, RealReductiveGroup.lieAlgebra (R.zeroReductive hI))
local notation "Test" => ManifoldTestFunction I R.zeroGroup
local notation "Idx" => List R.zeroGroupLieAlgebra × List R.zeroGroupLieAlgebra × {r : ℝ // 0 ≤ r}
local notation "U" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I R.zeroGroup)

private local instance : ChartedSpace (S).lieAlgebra R.zeroGroup := (S).expChartedSpace
private local instance : LieGroup I ∞ R.zeroGroup := (S).lieGroup ∞
private local instance : LieGroup I (minSmoothness ℝ 3) R.zeroGroup := (S).lieGroup _

/-- A compactly supported Schwartz function is a test in the exponential manifold charts. -/
theorem mem_zero_test (f : schwartzSubmodule d) (hf : HasCompactSupport f.val) :
    f.val ∈ manifoldTestFunctions I R.zeroGroup :=
  ⟨fun g => (S).contMDiffAt_iff_contDiffAt_mul_exp.mpr (f.property.1 g), hf⟩

private def zeroTestSchwartz : Test →ₗ[ℂ] schwartzSubmodule d where
  toFun f := ⟨f.val, R.isSmoothOnZeroGroup_of_contMDiff hI f.contMDiff, by
    intro left right r hr
    obtain ⟨hF, hcomp⟩ := smooth_and_compact_mixedInvariantDerivative R hI
      f.contMDiff f.hasCompactSupport left right
    exact nu_lt_top_of_compactSupport hF.continuous hcomp d hr⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem merge_zero_test_bounds {p q : Test → ℝ}
    (hp : ∃ (C : ℝ≥0) (n : ℕ) (i : Fin n → Idx), ∀ f : Test,
      p f ≤ (C : ℝ) * ∑ k, schwartzSeminormFamily d (i k) (R.zeroTestSchwartz hI d f))
    (hq : ∃ (C : ℝ≥0) (n : ℕ) (i : Fin n → Idx), ∀ f : Test,
      q f ≤ (C : ℝ) * ∑ k, schwartzSeminormFamily d (i k) (R.zeroTestSchwartz hI d f)) :
    ∃ (C : ℝ≥0) (n : ℕ) (i : Fin n → Idx), ∀ f : Test,
      p f + q f ≤ (C : ℝ) * ∑ k, schwartzSeminormFamily d (i k) (R.zeroTestSchwartz hI d f) := by
  obtain ⟨a, m, i, hi⟩ := hp
  obtain ⟨b, n, j, hj⟩ := hq
  refine ⟨max a b, m + n, Fin.append i j, fun f => ?_⟩
  rw [Fin.sum_univ_add, mul_add]
  simp only [Fin.append_left, Fin.append_right]
  exact add_le_add ((hi f).trans (mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr (le_max_left a b)) (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)))
    ((hj f).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right a b))
      (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)))

private theorem zero_test_gen (Y : (S).lieAlgebra) (f : (S).smoothTestFunctions) :
    ((S).envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] Y)) f).val =
      R.leftInvariantDerivative Y f.val := by
  funext x
  rw [(S).envelopingTestAction_ι_tmul_apply, one_smul]
  exact ((S).hasDerivAt_mul_exp_groupDirectionalValue f.property.1 Y x).deriv.symm

private theorem zero_test_bound (s : {r : ℝ // 0 ≤ r}) (z : U)
    (w : List R.zeroGroupLieAlgebra) :
    ∃ (C : ℝ≥0) (n : ℕ) (i : Fin n → Idx), ∀ f : Test,
      schwartzSeminormFamily d (w, [], s)
          (R.zeroTestSchwartz hI d (rightRegularTestEnvelopingAction z f)) ≤
        (C : ℝ) * ∑ k, schwartzSeminormFamily d (i k) (R.zeroTestSchwartz hI d f) := by
  obtain ⟨u, rfl⟩ := (S).chartEnvelopingHom_surjective z
  change ∃ (C : ℝ≥0) (n : ℕ) (i : Fin n → Idx), ∀ f : (S).smoothTestFunctions,
    schwartzSeminormFamily d (w, [], s) (R.zeroTestSchwartz hI d ((S).envelopingTestAction u f)) ≤
      (C : ℝ) * ∑ k, schwartzSeminormFamily d (i k) (R.zeroTestSchwartz hI d f)
  induction u using complexEnvelopingRealLeftInduction (S) generalizing w with
  | h1 =>
    refine ⟨1, 1, fun _ => (w, [], s), fun f => ?_⟩
    simp only [map_one, Module.End.one_apply, Fin.sum_univ_one, NNReal.coe_one, one_mul, le_refl]
  | hadd u v hu hv =>
    obtain ⟨C, n, i, h⟩ := R.merge_zero_test_bounds hI d (hu w) (hv w)
    refine ⟨C, n, i, fun f => ?_⟩
    rw [map_add, LinearMap.add_apply]
    exact (map_add_le_add (schwartzSeminormFamily d (w, [], s))
      (R.zeroTestSchwartz hI d ((S).envelopingTestAction u f))
      (R.zeroTestSchwartz hI d ((S).envelopingTestAction v f))).trans (h f)
  | hsmul c u hu =>
    obtain ⟨C, n, i, h⟩ := hu w
    refine ⟨‖c‖₊ * C, n, i, fun f => ?_⟩
    rw [map_smul, LinearMap.smul_apply]
    change schwartzSeminormFamily d (w, [], s)
      (c • R.zeroTestSchwartz hI d ((S).envelopingTestAction u f)) ≤ _
    rw [map_smul_eq_mul, NNReal.coe_mul,
      coe_nnnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h f) (norm_nonneg _)
  | hgen Y u hu =>
    let X : R.zeroGroupLieAlgebra := Y
    obtain ⟨C, n, i, h⟩ := hu (w ++ [X])
    refine ⟨C, n, i, fun f => ?_⟩
    rw [map_mul, Module.End.mul_apply]
    refine le_trans (le_of_eq ?_) (h f)
    change (schwartzDerivativeSeminorm d w [] s
      ((S).envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] Y))
        ((S).envelopingTestAction u f)).val).toReal =
      (schwartzDerivativeSeminorm d (w ++ [X]) [] s ((S).envelopingTestAction u f).val).toReal
    rw [R.zero_test_gen hI, schwartzDerivativeSeminorm, schwartzDerivativeSeminorm,
      mixedInvariantDerivative, mixedInvariantDerivative, List.foldr_append]
    rfl

/-- A finite family of right regular enveloping operators, in particular central ones,
acts on compact tests with a common bound for the order-zero Schwartz seminorm. -/
theorem exists_central_test_bounds {l : ℕ} (z : Fin l → U) (s : {r : ℝ // 0 ≤ r}) :
    ∃ (C : ℝ≥0) (n : ℕ) (i : Fin n → Idx),
      ∀ (f : schwartzSubmodule d) (hf : HasCompactSupport f.val),
        ∃ g : Fin l → schwartzSubmodule d, (∀ j, HasCompactSupport (g j).val) ∧
          (∀ j, schwartzSeminormFamily d ([], [], s) (g j) ≤
            (C : ℝ) * ∑ k, schwartzSeminormFamily d (i k) f) ∧
          ∀ j, (g j).val = (rightRegularTestEnvelopingAction (z j)
            (⟨f.val, R.mem_zero_test hI d f hf⟩ : Test)).val := by
  let D (j : Fin l) (f : Test) := R.zeroTestSchwartz hI d (rightRegularTestEnvelopingAction (z j) f)
  let p (j : Fin l) (f : Test) := schwartzSeminormFamily d ([], [], s) (D j f)
  have hb (t : Finset (Fin l)) :
      ∃ (C : ℝ≥0) (n : ℕ) (i : Fin n → Idx), ∀ f : Test,
        ∑ j ∈ t, p j f ≤ (C : ℝ) * ∑ k, schwartzSeminormFamily d (i k) (R.zeroTestSchwartz hI d f) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, 0, Fin.elim0, by simp⟩
    | insert j t hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact R.merge_zero_test_bounds hI d (R.zero_test_bound hI d s (z j) []) ih
  obtain ⟨C, n, i, h⟩ := hb Finset.univ
  refine ⟨C, n, i, fun f hf => ?_⟩
  let F : Test := ⟨f.val, R.mem_zero_test hI d f hf⟩
  refine ⟨fun j => D j F, fun j => (rightRegularTestEnvelopingAction (z j) F).property.2,
    fun j => ?_, fun _ => rfl⟩
  exact (Finset.single_le_sum (f := fun a => p a F) (fun _ _ => apply_nonneg _ _)
    (Finset.mem_univ j)).trans (h F)

end Langlands.RealReductive.RealReductiveGroup
