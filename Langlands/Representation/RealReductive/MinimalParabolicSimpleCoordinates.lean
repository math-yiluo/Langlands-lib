import Langlands.Representation.RealReductive.ChamberPointRootKernel
import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.InducedSplitCentralAction
import Langlands.Representation.RealReductive.MinimalParabolicSimpleRoots

/-! # Simple-root coordinates on a minimal split part -/

noncomputable section

open Langlands.Shimura
open scoped BigOperators

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The simple restricted roots have common kernel the central split directions. -/
theorem mem_centralSplitRange_iff_simpleRestrictedRoots {H : P.splitPart} :
    H ∈ P.centralSplitRange ↔
      ∀ i : P.simpleRestrictedRoots, (i : Module.Dual ℝ P.splitPart) H = 0 := by
  constructor
  · rintro ⟨X, rfl⟩ i
    exact IsRoot.apply_centralSplitInclusion P i.property.1.1 X
  · intro h
    have hpos {α : Module.Dual ℝ P.splitPart} (hα : α ∈ P.positiveRoots) : α H = 0 := by
      obtain ⟨n, hn⟩ := P.exists_sum_simpleRestrictedRoots hα
      rw [hn]
      simp only [LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply,
        h, smul_zero, Finset.sum_const_zero]
    have hroot {α : Module.Dual ℝ P.splitPart} (hα : P.IsRoot α) : α H = 0 := by
      rcases lt_or_gt_of_ne (P.isRoot_apply_regularElement_ne_zero hα) with hneg | hpos'
      · have hk := hpos (α := -α) ⟨P.isRoot_neg hα, by simpa using hneg⟩
        simpa using hk
      · exact hpos ⟨hα, hpos'⟩
    have hker : R.lieAlgebra.toSubmodule ≤ LinearMap.ker (adOp (H : 𝔸)) := by
      rw [← P.iSup_rootSpace_eq_lieAlgebra]
      refine iSup_le fun α Y hY => LinearMap.mem_ker.mpr ?_
      change (H : 𝔸) * Y - Y * (H : 𝔸) = 0
      rw [(P.mem_rootSpace.mp hY).2 H]
      by_cases hα : α = 0
      · simp [hα]
      by_cases hb : P.rootSpace α = ⊥
      · rw [hb, Submodule.mem_bot] at hY
        simp [hY]
      · rw [hroot ⟨hα, hb⟩, zero_smul]
    let X : R.lieAlgebra := ⟨H, P.splitPart_le H.property⟩
    have hX : X ∈ R.lieSplitComponent :=
      R.mem_lieSplitComponent_iff_commute.mpr ⟨P.dagger_eq H H.property, fun Y =>
        sub_eq_zero.mp (LinearMap.mem_ker.mp (hker Y.property))⟩
    exact ⟨⟨X, hX⟩, Subtype.ext rfl⟩

/-- Simultaneous evaluation by all simple restricted roots. -/
def simpleRootEvaluation : P.splitPart →ₗ[ℝ] (P.simpleRestrictedRoots → ℝ) :=
  LinearMap.pi fun i => (i : Module.Dual ℝ P.splitPart)

@[simp]
theorem simpleRootEvaluation_apply (H : P.splitPart) (i : P.simpleRestrictedRoots) :
    P.simpleRootEvaluation H i = (i : Module.Dual ℝ P.splitPart) H :=
  rfl

theorem ker_simpleRootEvaluation : LinearMap.ker P.simpleRootEvaluation = P.centralSplitRange := by
  ext H
  rw [P.mem_centralSplitRange_iff_simpleRestrictedRoots, LinearMap.mem_ker]
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

theorem simpleRootEvaluation_surjective (hP : P.IsMinimal) :
    Function.Surjective P.simpleRootEvaluation := by
  classical
  rw [← LinearMap.dualMap_injective_iff, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  have hsum : ∑ i : P.simpleRestrictedRoots,
      φ (Pi.single i (1 : ℝ)) • (i : Module.Dual ℝ P.splitPart) = 0 := by
    ext H
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    calc
      ∑ i : P.simpleRestrictedRoots,
          φ (Pi.single i (1 : ℝ)) * (i : Module.Dual ℝ P.splitPart) H =
          ∑ i, φ (Pi.single i (P.simpleRootEvaluation H i)) := by
        apply Finset.sum_congr rfl
        intro i _
        have hs : P.simpleRootEvaluation H i • Pi.single i (1 : ℝ) =
            Pi.single i (P.simpleRootEvaluation H i) := by
          rw [← Pi.single_smul', smul_eq_mul, mul_one]
        rw [← hs, map_smul, smul_eq_mul, P.simpleRootEvaluation_apply, mul_comm]
      _ = φ (P.simpleRootEvaluation H) := by rw [← map_sum, Finset.univ_sum_single]
      _ = 0 := DFunLike.congr_fun hφ H
  have h := Fintype.linearIndependent_iff.mp (P.linearIndependent_simpleRestrictedRoots hP) _ hsum
  apply (Pi.basisFun ℝ P.simpleRestrictedRoots).ext
  intro i
  simpa only [Pi.basisFun_apply, LinearMap.zero_apply] using h i

/-- Evaluation by the simple roots gives coordinates on the orthogonal complement of
the central split directions. -/
def simpleRootCoordinates (hP : P.IsMinimal) :
    P.centralSplitOrthogonal ≃ₗ[ℝ] (P.simpleRestrictedRoots → ℝ) := by
  let e := P.simpleRootEvaluation.comp P.centralSplitOrthogonal.subtype
  refine LinearEquiv.ofBijective e ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro H hH
    have h := LinearMap.mem_ker.mpr (show P.simpleRootEvaluation (H : P.splitPart) = 0 from hH)
    rw [P.ker_simpleRootEvaluation] at h
    exact Subtype.ext (Submodule.disjoint_def.mp P.isCompl_centralSplitRange.disjoint _ h H.property)
  · intro x
    obtain ⟨T, rfl⟩ := P.simpleRootEvaluation_surjective hP x
    let d := Submodule.prodEquivOfIsCompl _ _ P.isCompl_centralSplitRange
    let W := d.symm T
    have hW : (W.1 : P.splitPart) + (W.2 : P.splitPart) = T := d.apply_symm_apply T
    have hzero : P.simpleRootEvaluation (W.1 : P.splitPart) = 0 := by
      rw [← LinearMap.mem_ker, P.ker_simpleRootEvaluation]
      exact W.1.property
    exact ⟨W.2, by rw [← hW, map_add, hzero, zero_add]; rfl⟩

@[simp]
theorem simpleRootCoordinates_apply (hP : P.IsMinimal) (H : P.centralSplitOrthogonal)
    (i : P.simpleRestrictedRoots) :
    P.simpleRootCoordinates hP H i = (i : Module.Dual ℝ P.splitPart) H :=
  rfl

/-- A split vector is described by its central component and its simple-root values. -/
def splitSimpleRootCoordinates (hP : P.IsMinimal) :
    P.splitPart ≃ₗ[ℝ] P.centralSplitRange × (P.simpleRestrictedRoots → ℝ) :=
  (Submodule.prodEquivOfIsCompl _ _ P.isCompl_centralSplitRange).symm.trans
    (LinearEquiv.prodCongr (LinearEquiv.refl ℝ _) (P.simpleRootCoordinates hP))

theorem splitSimpleRootCoordinates_snd_apply (hP : P.IsMinimal) (H : P.splitPart)
    (i : P.simpleRestrictedRoots) :
    (P.splitSimpleRootCoordinates hP H).2 i = (i : Module.Dual ℝ P.splitPart) H := by
  let d := Submodule.prodEquivOfIsCompl _ _ P.isCompl_centralSplitRange
  let W := d.symm H
  have hW : (W.1 : P.splitPart) + (W.2 : P.splitPart) = H := d.apply_symm_apply H
  have hzero := P.mem_centralSplitRange_iff_simpleRestrictedRoots.mp W.1.property i
  change (i : Module.Dual ℝ P.splitPart) (W.2 : P.splitPart) = _
  rw [← hW, map_add, hzero, zero_add]

theorem mem_openPositiveChamber_iff_simpleRestrictedRoots {H : P.splitPart} :
    H ∈ P.openPositiveChamber ↔
      ∀ i : P.simpleRestrictedRoots, 0 < (i : Module.Dual ℝ P.splitPart) H := by
  constructor
  · exact fun h i => h i i.property.1
  · intro h α hα
    obtain ⟨n, hn⟩ := P.exists_sum_simpleRestrictedRoots hα
    have hne : ∃ i, n i ≠ 0 := by
      by_contra! hz
      exact hα.1.1 (by simpa only [hz, zero_nsmul, Finset.sum_const_zero] using hn)
    obtain ⟨i, hi⟩ := hne
    rw [hn]
    simp only [LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (h j).le)
      ⟨i, Finset.mem_univ _, mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) (h i)⟩

theorem mem_closedPositiveChamber_iff_simpleRestrictedRoots {H : P.splitPart} :
    H ∈ P.closedPositiveChamber ↔
      ∀ i : P.simpleRestrictedRoots, 0 ≤ (i : Module.Dual ℝ P.splitPart) H := by
  constructor
  · exact fun h i => h i i.property.1
  · intro h α hα
    obtain ⟨n, hn⟩ := P.exists_sum_simpleRestrictedRoots hα
    rw [hn]
    simp only [LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (h i)

end Langlands.RealReductive.ParabolicPair
