import Langlands.Representation.Archimedean.CoverCompactSmoothSeminorm
import Langlands.Representation.Archimedean.CoverOppositeCompactTest

/-!
# Operator estimates in compact left derivative seminorms

An operator intertwining the left derivatives inherits bounds in all the
compact seminorms from the supremum-norm bound and the first-order error bound.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Analysis

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] (p : E →* G)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (σ : P.coverM p →* (V →L[ℂ] V))

local notation "K" => R.coverMaximalCompact p
local notation "𝔨" => R.realKAlgebra
local notation "S" => P.compactSmooth p σ
local notation "ι" => P.compactSmoothToContinuousMap p σ

/-- Restrict a bounded operator on continuous functions to smooth compact
sections when its values on these sections are again smooth sections. -/
def compactSmoothOperator (T : C(K, V) →L[ℂ] C(K, V))
    (hT : ∀ u : S, ((T (ι u) : C(K, V)) : K → V) ∈ S) : S →ₗ[ℂ] S :=
  ((ContinuousMap.coeFnLinearMap ℂ).comp (T.toLinearMap.comp ι)).codRestrict S hT

@[simp] theorem compactSmoothToContinuousMap_operator (T : C(K, V) →L[ℂ] C(K, V))
    (hT : ∀ u : S, ((T (ι u) : C(K, V)) : K → V) ∈ S) (u : S) :
    ι (P.compactSmoothOperator p σ T hT u) = T (ι u) :=
  ContinuousMap.ext fun _ => rfl

variable [IsTopologicalGroup E] [CompleteSpace V] (hp : IsFiniteCentralCover p)
  [CompactSpace (R.coverMaximalCompact p)]

local notation "L" => P.compactSmoothLeftWord p σ hp

/-- The restricted operator intertwines all left word derivatives when the
original operator commutes with compact left translations. -/
theorem compactSmoothLeftWord_operator (T : C(K, V) →L[ℂ] C(K, V))
    (hT : ∀ u : S, ((T (ι u) : C(K, V)) : K → V) ∈ S)
    (hcomm : ∀ r v, T (compactLeftTranslate r v) = compactLeftTranslate r (T v))
    (w : List 𝔨) (u : S) :
    L w (P.compactSmoothOperator p σ T hT u) = T (L w u) := by
  simp only [compactSmoothLeftWord_apply, compactSmoothToContinuousMap_operator]
  exact (R.coverCompactLeftWordDerivative_map p hp (T.restrictScalars ℝ) hcomm (ι u) u.property.1).2 w

variable {d : ℕ} (b : Module.Basis (Fin d) ℝ R.realKAlgebra)

local notation "q" => P.compactSmoothLeftSeminorm p σ hp b

/-- The operator norm bounds every left derivative seminorm of the image
when the operator intertwines the left words. -/
theorem compactSmoothLeftSeminorm_operator_le
    (T : C(K, V) →L[ℂ] C(K, V)) (U : S →ₗ[ℂ] S)
    (hU : ∀ w u, L w (U u) = T (L w u)) {B : ℝ} (hB : ‖T‖ ≤ B) (m : ℕ) (u : S) :
    q m (U u) ≤ B * q m u := by
  rw [compactSmoothLeftSeminorm_apply, compactSmoothLeftSeminorm_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [hU]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

private theorem sum_compactSmoothLeftWord_cons_le (m : ℕ) (u : S) :
    ∑ w ∈ compactBasisWords d m, ∑ i, ‖L (b i :: w.map b) u‖ ≤ q (m + 1) u := by
  let wds := (compactBasisWords d m).product (Finset.univ : Finset (Fin d))
  let prepend (wi : List (Fin d) × Fin d) : List (Fin d) := wi.2 :: wi.1
  let N (w : List (Fin d)) := ‖L (w.map b) u‖
  have hinj : Set.InjOn prepend wds := by
    rintro ⟨w, i⟩ _ ⟨v, j⟩ _ h
    change i :: w = j :: v at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rfl
  have hsub : wds.image prepend ⊆ compactBasisWords d (m + 1) := by
    intro w hw
    obtain ⟨⟨v, i⟩, hv, rfl⟩ := Finset.mem_image.mp hw
    exact mem_compactBasisWords.mpr (Nat.succ_le_succ (mem_compactBasisWords.mp (Finset.mem_product.mp hv).1))
  rw [compactSmoothLeftSeminorm_apply]
  calc
    _ = ∑ wi ∈ wds, N (prepend wi) :=
      (Finset.sum_product (compactBasisWords d m) Finset.univ (N ∘ prepend)).symm
    _ = ∑ w ∈ wds.image prepend, N w := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _

include hp in
/-- A first-order supremum-norm error estimate transfers to every left
derivative seminorm with a loss of one derivative. For the fixed cover and
coefficients, the transfer factor depends only on the directions, basis, and `D`. -/
theorem exists_compactSmoothLeftSeminorm_error_le {j : ℕ} (X : Fin j → 𝔨)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ),
      ∀ (T : C(K, V) →L[ℂ] C(K, V)) (U : S →ₗ[ℂ] S),
        (∀ w u, L w (U u) = T (L w u)) →
        ∀ {a : ℝ}, 0 ≤ a →
          (∀ (v : C(K, V)) (hv : (v : K → V) ∈ S),
            ‖T v - v‖ ≤ a * (‖v‖ + D * ∑ i, ‖R.coverCompactRightDerivative p v hv.1 (X i)‖)) →
          ∀ m u, q m (U u - u) ≤ C * a * q (m + 1) u := by
  choose B hB hDeriv using fun i => R.exists_norm_coverCompactRightDerivative_le_left
    (V := V) p hp b (X i)
  let C₀ := D * ∑ i, B i
  have hC₀ : 0 ≤ C₀ := mul_nonneg hD (Finset.sum_nonneg fun i _ => hB i)
  refine ⟨1 + C₀, by positivity, fun T U hU a ha hsmall m u => ?_⟩
  let F (w : List (Fin d)) := L (w.map b) u
  have hF (w : List (Fin d)) : (F w : K → V) ∈ S :=
    P.compactSmoothLeftWord_mem p σ hp (w.map b) u
  let M (w : List (Fin d)) := ∑ i, ‖L (b i :: w.map b) u‖
  have hDerivSum (w : List (Fin d)) :
      ∑ i, ‖R.coverCompactRightDerivative p (F w) (hF w).1 (X i)‖ ≤ (∑ i, B i) * M w := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    exact hDeriv i (F w) (hF w).1 _ rfl
  have hM : (∑ w ∈ compactBasisWords d m, M w) ≤ q (m + 1) u :=
    P.sum_compactSmoothLeftWord_cons_le p σ hp b m u
  have hq : q m u ≤ q (m + 1) u :=
    P.compactSmoothLeftSeminorm_mono p σ hp b (Nat.le_succ m) u
  calc
    q m (U u - u) = ∑ w ∈ compactBasisWords d m, ‖T (F w) - F w‖ := by
      simp only [compactSmoothLeftSeminorm_apply, F, map_sub, hU]
    _ ≤ ∑ w ∈ compactBasisWords d m, a * (‖F w‖ + C₀ * M w) := by
      refine Finset.sum_le_sum fun w _ => (hsmall (F w) (hF w)).trans ?_
      apply mul_le_mul_of_nonneg_left _ ha
      rw [show C₀ = D * ∑ i, B i from rfl, mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hDerivSum w) hD)
    _ = a * (q m u + C₀ * ∑ w ∈ compactBasisWords d m, M w) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, compactSmoothLeftSeminorm_apply]
    _ ≤ a * (q (m + 1) u + C₀ * q (m + 1) u) :=
      mul_le_mul_of_nonneg_left (add_le_add hq (mul_le_mul_of_nonneg_left hM hC₀)) ha
    _ = (1 + C₀) * a * q (m + 1) u := by ring

end Langlands.RealReductive.ParabolicPair
