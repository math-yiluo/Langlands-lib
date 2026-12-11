import Langlands.Representation.RealReductive.CentralSplitExponent
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive
import Mathlib.LinearAlgebra.QuadraticForm.Dual

/-! # Simple restricted roots of a minimal parabolic -/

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

/-- The positive restricted roots that are indecomposable as sums of positive roots. -/
def simpleRestrictedRoots : Set (Module.Dual ℝ P.splitPart) :=
  {α | RealReductiveGroup.IsSimpleRoot P.positiveRoots α}

theorem simpleRestrictedRoots_finite : P.simpleRestrictedRoots.Finite :=
  P.positiveRoots_finite.subset fun _ h => h.1

instance : Fintype P.simpleRestrictedRoots :=
  P.simpleRestrictedRoots_finite.fintype

/-- Each positive restricted root is a nonnegative integer combination of simple roots. -/
theorem exists_sum_simpleRestrictedRoots {α : Module.Dual ℝ P.splitPart}
    (hα : α ∈ P.positiveRoots) :
    ∃ n : P.simpleRestrictedRoots → ℕ, α = ∑ i, n i • (i : Module.Dual ℝ P.splitPart) := by
  classical
  let S := P.positiveRoots_finite.toFinset
  let rank (β : Module.Dual ℝ P.splitPart) :=
    (S.filter fun γ => γ P.regularElement < β P.regularElement).card
  have hrank {β γ : Module.Dual ℝ P.splitPart} (hβ : β ∈ P.positiveRoots)
      (h : β P.regularElement < γ P.regularElement) : rank β < rank γ := by
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).2 ⟨β, ?_, ?_⟩
    · intro δ hδ
      obtain ⟨hδS, hδβ⟩ := Finset.mem_filter.mp hδ
      exact Finset.mem_filter.mpr ⟨hδS, hδβ.trans h⟩
    · exact Finset.mem_filter.mpr ⟨P.positiveRoots_finite.mem_toFinset.mpr hβ, h⟩
    · exact fun hb => (lt_irrefl _) (Finset.mem_filter.mp hb).2
  suffices h : ∀ m : ℕ, ∀ β ∈ P.positiveRoots, rank β = m →
      ∃ n : P.simpleRestrictedRoots → ℕ, β = ∑ i, n i • (i : Module.Dual ℝ P.splitPart) from
    h _ α hα rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro β hβ hm
    by_cases hs : β ∈ P.simpleRestrictedRoots
    · refine ⟨Pi.single (⟨β, hs⟩ : P.simpleRestrictedRoots) 1, ?_⟩
      simp [Pi.single_apply, ite_smul]
    have hdec : ∃ γ ∈ P.positiveRoots, ∃ δ ∈ P.positiveRoots, β = γ + δ := by
      by_contra h
      push Not at h
      exact hs ⟨hβ, h⟩
    obtain ⟨γ, hγ, δ, hδ, rfl⟩ := hdec
    have hγlt : γ P.regularElement < (γ + δ) P.regularElement := by
      rw [LinearMap.add_apply]
      exact lt_add_of_pos_right _ hδ.2
    have hδlt : δ P.regularElement < (γ + δ) P.regularElement := by
      rw [LinearMap.add_apply]
      exact lt_add_of_pos_left _ hγ.2
    obtain ⟨p, hp⟩ := ih _ (hm ▸ hrank hγ hγlt) γ hγ rfl
    obtain ⟨q, hq⟩ := ih _ (hm ▸ hrank hδ hδlt) δ hδ rfl
    exact ⟨p + q, by simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, ← hp, ← hq]⟩

private theorem not_isRoot_sub_of_simple {α β : Module.Dual ℝ P.splitPart}
    (hα : α ∈ P.simpleRestrictedRoots) (hβ : β ∈ P.simpleRestrictedRoots) :
    ¬ P.IsRoot (β - α) := by
  intro h
  rcases lt_or_gt_of_ne (P.isRoot_apply_regularElement_ne_zero h) with hn | hp
  · have hpos : -(β - α) ∈ P.positiveRoots :=
      ⟨P.isRoot_neg h, by simpa only [LinearMap.neg_apply, neg_pos] using hn⟩
    exact hα.2 β hβ.1 (-(β - α)) hpos (by abel)
  · exact hβ.2 (β - α) ⟨h, hp⟩ α hα.1 (by abel)

private theorem involutionTraceForm_adOp (X Y Z : 𝔸) :
    involutionTraceForm R.dagger (adOp X Y) Z =
      involutionTraceForm R.dagger Y (adOp (R.dagger X) Z) := by
  simp only [adOp_apply, map_sub, LinearMap.sub_apply]
  rw [involutionTraceForm_mul_left, involutionTraceForm_mul_right]

/-- Distinct simple restricted roots have nonpositive trace pairing. -/
theorem simpleRestrictedRoot_apply_traceDual_nonpos (hP : P.IsMinimal)
    {α β : Module.Dual ℝ P.splitPart} (hα : α ∈ P.simpleRestrictedRoots)
    (hβ : β ∈ P.simpleRestrictedRoots) (hne : α ≠ β)
    {H : P.splitPart} (hH : P.IsTraceDual α H) : β H ≤ 0 := by
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.1.2
  obtain ⟨Y, hY, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ.1.1.2
  let Z : P.splitPart :=
    ⟨X * R.dagger X - R.dagger X * X, P.commutator_dagger_mem_splitPart hP hX⟩
  let c := traceForm X (R.dagger X)
  have hc : 0 < c := by
    change 0 < traceForm X (R.dagger X)
    rw [traceForm_comm]
    exact traceForm_dagger_self_pos (R := R) hX0
  have hZ : Z = c • H := by
    have hZdual : P.IsTraceDual (c • α) Z := fun T => by
      change traceForm (X * R.dagger X - R.dagger X * X) (T : 𝔸) = c * α T
      rw [P.traceForm_commutator_dagger hX, mul_comm]
    apply hZdual.unique
    intro T
    change traceForm (c • (H : 𝔸)) (T : 𝔸) = c * α T
    rw [traceForm_smul_left, hH T]
  have hlower : adOp (R.dagger X) Y = 0 := by
    have hbot : P.rootSpace (β - α) = ⊥ := by
      by_contra hb
      exact P.not_isRoot_sub_of_simple hα hβ ⟨sub_ne_zero.mpr hne.symm, hb⟩
    have h := P.lie_mem_rootSpace (P.dagger_mem_rootSpace hX) hY
    simpa only [adOp_apply, add_comm (-α) β, ← sub_eq_add_neg, hbot, Submodule.mem_bot] using h
  have hcomm : adOp (Z : 𝔸) Y = -(adOp (R.dagger X) (adOp X Y)) := by
    change adOp (X * R.dagger X - R.dagger X * X) Y = _
    rw [adOp_commutator, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      hlower, map_zero, zero_sub]
  let B := involutionTraceForm R.dagger
  have hB (W : 𝔸) : 0 ≤ B W W := by
    by_cases hW : W = 0
    · simp [hW]
    · exact (involutionTraceForm_self_pos R.dagger_isPositive hW).le
  have hv := congrArg (fun W => B W Y) hcomm
  change B (adOp (Z : 𝔸) Y) Y = B (-(adOp (R.dagger X) (adOp X Y))) Y at hv
  have hZad : adOp (Z : 𝔸) Y = β Z • Y := (P.mem_rootSpace.mp hY).2 Z
  rw [hZad, map_smul, LinearMap.smul_apply, smul_eq_mul, map_neg,
    LinearMap.neg_apply] at hv
  have hadj : B (adOp (R.dagger X) (adOp X Y)) Y = B (adOp X Y) (adOp X Y) := by
    simpa only [B, R.dagger.apply_apply] using
      (involutionTraceForm_adOp (R := R) (R.dagger X) (adOp X Y) Y)
  rw [hadj] at hv
  have hβZ : β Z ≤ 0 :=
    nonpos_of_mul_nonpos_left (hv.trans_le (neg_nonpos.mpr (hB _)))
      (involutionTraceForm_self_pos R.dagger_isPositive hY0)
  rw [hZ, map_smul, smul_eq_mul] at hβZ
  exact nonpos_of_mul_nonpos_right hβZ hc

/-- The simple restricted roots of a minimal parabolic are linearly independent. -/
theorem linearIndependent_simpleRestrictedRoots (hP : P.IsMinimal) :
    LinearIndependent ℝ (fun i : P.simpleRestrictedRoots => (i : Module.Dual ℝ P.splitPart)) := by
  classical
  choose H hH using fun i : P.simpleRestrictedRoots => P.exists_isTraceDual hP i.property.1.1
  have hpos : P.splitTraceForm.toQuadraticMap.PosDef := by
    intro T hT
    rw [LinearMap.BilinMap.toQuadraticMap_apply, P.splitTraceForm_apply]
    exact P.traceForm_self_pos_of_mem T.property (fun e => hT (Subtype.ext e))
  have hli : LinearIndependent ℝ H :=
    P.splitTraceForm.linearIndependent_of_pairwise_le_zero hpos
      (P.splitTraceForm.flip P.regularElement) H
      (fun i => by
        change 0 < P.splitTraceForm (H i) P.regularElement
        rw [P.splitTraceForm_apply, hH i]
        exact i.property.1.2)
      (fun i j hij => by
        change P.splitTraceForm (H i) (H j) ≤ 0
        rw [P.splitTraceForm_apply, hH i]
        exact P.simpleRestrictedRoot_apply_traceDual_nonpos hP j.property i.property
          (fun e => hij (Subtype.ext e.symm)) (hH j))
  have hker : LinearMap.ker P.splitTraceForm = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro T hT
    by_contra hn
    exact (hpos T hn).ne' (DFunLike.congr_fun hT T)
  have heq : (fun i : P.simpleRestrictedRoots => (i : Module.Dual ℝ P.splitPart)) =
      P.splitTraceForm ∘ H := by
    funext i
    ext T
    exact (hH i T).symm
  rw [heq]
  exact hli.map' _ hker

end Langlands.RealReductive.ParabolicPair
