import Langlands.Analysis.CompactMixedTranslationDerivative
import Langlands.Representation.Archimedean.CoverCompactLeftDerivative

/-!
# Mixed derivative words on compact covering subgroups

Continuous right derivatives can be iterated with left derivatives, which
commute with every right direction.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Function Multiplicative Langlands.Analysis

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompactSpace (R.coverMaximalCompact p)]

local notation "K" => R.coverMaximalCompact p
local notation "γ" => R.compactOneParameter p
local notation "𝔨" => R.realKAlgebra

include hp

/-- A function smooth along the right translations has all its right word
variations in the supremum norm. -/
theorem exists_coverCompactRightTranslate_derivativeFamily (u : C(K, V)) (hu : IsSmoothAlong γ u) :
    ∃ D : List 𝔨 → C(K, V), D [] = u ∧
      ∀ X w, HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (ofAdd t)) (D w)) (D (X :: w)) 0 := by
  obtain ⟨d, hd₀, hc, hd⟩ := hu
  let D (w : List 𝔨) : C(K, V) := ⟨d w, hc w⟩
  exact ⟨D, ContinuousMap.ext fun k => congrFun hd₀ k, fun X w =>
    hasDerivAt_compactRightTranslate (γ X) (R.continuous_compactOneParameter p hp X)
      (D w) (D (X :: w)) (hd X w)⟩

/-- Compute a mixed derivative by applying the left word to each member of
a family of right derivatives. -/
def coverCompactMixedDerivative {d : ℕ} (b : Module.Basis (Fin d) ℝ 𝔨)
    (D : List 𝔨 → C(K, V)) : List 𝔨 → List 𝔨 → C(K, V)
  | [], w => D w
  | X :: l, w => R.coverCompactLeftDerivativeOfBasis p hp b X
      (fun i => coverCompactMixedDerivative b D l (b i :: w))

/-- A fixed left word is bounded by finitely many right words of its length. -/
theorem exists_norm_coverCompactMixedDerivative_le {d : ℕ}
    (b : Module.Basis (Fin d) ℝ 𝔨) (l : List 𝔨) :
    ∃ (S : Finset (List 𝔨)) (B : ℝ), 0 ≤ B ∧
      (∀ v ∈ S, v.length = l.length) ∧
      ∀ (D : List 𝔨 → C(K, V)) (w : List 𝔨),
        ‖R.coverCompactMixedDerivative p hp b D l w‖ ≤ B * ∑ v ∈ S, ‖D (v ++ w)‖ := by
  classical
  induction l with
  | nil => exact ⟨{[]}, 1, zero_le_one, by simp, fun D w => by simp [coverCompactMixedDerivative]⟩
  | cons X l ih =>
    obtain ⟨S, B, hB, hS, hbd⟩ := ih
    obtain ⟨A, hA, ha⟩ := R.norm_coverCompactLeftDerivativeOfBasis_le (V := V) p hp b X
    let F (i : Fin d) : Finset (List 𝔨) := S.image (fun v => v ++ [b i])
    let T := Finset.univ.biUnion F
    refine ⟨T, A * (d * B), by positivity, ?_, ?_⟩
    · intro v hv
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
      simp [hS u hu]
    · intro D w
      let Z := ∑ v ∈ T, ‖D (v ++ w)‖
      have hterm (i : Fin d) : ‖R.coverCompactMixedDerivative p hp b D l (b i :: w)‖ ≤ B * Z := by
        refine (hbd D (b i :: w)).trans (mul_le_mul_of_nonneg_left ?_ hB)
        have hsubset : F i ⊆ T := Finset.subset_biUnion_of_mem F (Finset.mem_univ _)
        calc
          ∑ v ∈ S, ‖D (v ++ b i :: w)‖ = ∑ v ∈ F i, ‖D (v ++ w)‖ := by
            change _ = ∑ v ∈ S.image (fun v => v ++ [b i]), ‖D (v ++ w)‖
            rw [Finset.sum_image (fun _ _ _ _ h => List.append_left_injective [b i] h)]
            simp only [List.append_assoc, List.singleton_append]
          _ ≤ Z := Finset.sum_le_sum_of_subset_of_nonneg hsubset fun _ _ _ => norm_nonneg _
      change ‖R.coverCompactLeftDerivativeOfBasis p hp b X
        (fun i => R.coverCompactMixedDerivative p hp b D l (b i :: w))‖ ≤ A * (d * B) * Z
      calc
        _ ≤ A * ∑ i, ‖R.coverCompactMixedDerivative p hp b D l (b i :: w)‖ := ha _
        _ ≤ A * ∑ _ : Fin d, B * Z :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) hA
        _ = _ := by simp [mul_assoc]

private theorem hasDerivAt_coverCompactLeftTranslate_of_right {d : ℕ}
    (b : Module.Basis (Fin d) ℝ 𝔨) (X : 𝔨) (u : C(K, V)) (du : Fin d → C(K, V))
    (hdu : ∀ i, HasDerivAt (fun t : ℝ => compactRightTranslate (γ (b i) (ofAdd t)) u) (du i) 0) :
    HasDerivAt (fun t : ℝ => compactLeftTranslate (γ X (ofAdd t)) u)
      (R.coverCompactLeftDerivativeOfBasis p hp b X du) 0 := by
  apply R.hasDerivAt_coverCompactLeftTranslate_basis p hp b X u du
  intro i k
  simpa only [comp_def, ContinuousMap.evalCLM_apply, compactRightTranslate_apply] using
    (ContinuousMap.evalCLM ℝ k).hasFDerivAt.comp_hasDerivAt 0 (hdu i)

variable [CompleteSpace V]

/-- Right differentiation of a mixed word inserts the new direction before
the right word. -/
theorem hasDerivAt_coverCompactRightTranslate_mixed {d : ℕ}
    (b : Module.Basis (Fin d) ℝ 𝔨) (D : List 𝔨 → C(K, V))
    (hD : ∀ X w, HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (ofAdd t)) (D w)) (D (X :: w)) 0)
    (l : List 𝔨) (X : 𝔨) (w : List 𝔨) :
    HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (ofAdd t))
      (R.coverCompactMixedDerivative p hp b D l w))
      (R.coverCompactMixedDerivative p hp b D l (X :: w)) 0 := by
  induction l generalizing X w with
  | nil => exact hD X w
  | cons Y l ih =>
    exact hasDerivAt_compactRightTranslate_of_left (γ X) (R.continuous_compactOneParameter p hp X)
      (γ Y) (ih X w)
      (R.hasDerivAt_coverCompactLeftTranslate_of_right p hp b Y _ _ (fun i => ih (b i) w))
      (R.hasDerivAt_coverCompactLeftTranslate_of_right p hp b Y _ _ (fun i => ih (b i) (X :: w)))

/-- Left differentiation of a mixed word inserts the new direction before
the left word. -/
theorem hasDerivAt_coverCompactLeftTranslate_mixed {d : ℕ}
    (b : Module.Basis (Fin d) ℝ 𝔨) (D : List 𝔨 → C(K, V))
    (hD : ∀ X w, HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (ofAdd t)) (D w)) (D (X :: w)) 0)
    (l : List 𝔨) (X : 𝔨) (w : List 𝔨) :
    HasDerivAt (fun t : ℝ => compactLeftTranslate (γ X (ofAdd t))
      (R.coverCompactMixedDerivative p hp b D l w))
      (R.coverCompactMixedDerivative p hp b D (X :: l) w) 0 :=
  R.hasDerivAt_coverCompactLeftTranslate_of_right p hp b X _ _ fun i =>
    R.hasDerivAt_coverCompactRightTranslate_mixed p hp b D hD l (b i) w

end Langlands.RealReductive.RealReductiveGroup
