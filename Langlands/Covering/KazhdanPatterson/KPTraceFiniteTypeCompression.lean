import Langlands.Covering.KazhdanPatterson.KPTraceSphericalSmoothing
import Langlands.Representation.Archimedean.FormalAdjointCommutant

/-! # Finite rank from commutation on a set of double coset representatives -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Langlands.Archimedean Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped _root_.InnerProductSpace
open private extend_commutation from Langlands.Covering.KazhdanPatterson.KPTraceSphericalSmoothing

variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (π : G →* (H →L[ℂ] H))
  (T : H →L[ℂ] H) (K D : Subgroup G) [Fintype D] (A : Set G)

/-- A double coset decomposition with an operator whose translates by `K`
are spanned by the translates by the finite subgroup `D`. -/
structure KPTraceFiniteType : Prop where
  factor : ∀ g : G, ∃ k ∈ K, ∃ a ∈ A, ∃ l ∈ K, g = k * a * l
  le : D ≤ K
  diagonal : ∀ a ∈ A, ∀ d : D, Commute (d : G) a
  invariant : ∀ k ∈ K, π k * T = T * π k
  expansion : ∀ k ∈ K, ∃ t : D → ℂ, π k * T = ∑ d : D, t d • (π d.val * T)

namespace KPTraceFiniteType
variable {π T K D A} (h : KPTraceFiniteType π T K D A)

include h

section Algebraic
omit [CompleteSpace H]

/-- Compression at a representative commutes with `K`. -/
theorem commute {a : G} (ha : a ∈ A) {k : G} (hk : k ∈ K) :
    π k * (T * π a * T) = T * π a * T * π k := by
  obtain ⟨t, ht⟩ := h.expansion k hk
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ T (π k), ← h.invariant k hk, ht,
    Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have e := (h.diagonal a ha d).map π
  simp only [smul_mul_assoc, mul_smul_comm]
  rw [h.invariant _ (h.le d.property), mul_assoc T, e.eq, ← mul_assoc, mul_assoc,
    h.invariant _ (h.le d.property)]

theorem compression {a : G} (ha : a ∈ A) {k l : G} (hk : k ∈ K) (hl : l ∈ K) :
    T * π (k * a * l) * T = π (k * l) * (T * π a * T) := by
  rw [map_mul, map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← h.invariant k hk,
    mul_assoc _ (π l), h.invariant l hl, mul_assoc (π k) (π l), h.commute ha hl]
  simp only [mul_assoc]

theorem commute_insertion (hs : ∀ a ∈ A, ∀ b ∈ A,
    T * π a * T * π b * T = T * π b * T * π a * T)
    {a : G} (ha : a ∈ A) (g : G) :
    T * π g * T * π a * T = T * π a * T * π g * T := by
  obtain ⟨k, hk, b, hb, l, hl, rfl⟩ := h.factor g
  calc
    _ = π k * (T * π b * T * π a * T) * π l := by
      rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← h.invariant k hk,
        mul_assoc _ (π l) T, mul_assoc _ _ (π a), mul_assoc _ _ T,
        mul_assoc (π l) T (π a), mul_assoc (π l), h.commute ha hl]
      simp only [mul_assoc]
    _ = π k * (T * π a * T * π b * T) * π l := by rw [hs b hb a ha]
    _ = _ := by
      rw [map_mul, map_mul, ← mul_assoc _ (π k * π b), ← mul_assoc _ (π k),
        ← h.commute ha hk, mul_assoc _ (π l), h.invariant l hl]
      simp only [mul_assoc]

end Algebraic

variable (hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
  (hi : IsTopologicallyIrreducible π)
  (hs : ∀ a ∈ A, ∀ b ∈ A, T * π a * T * π b * T = T * π b * T * π a * T)
include hu hi hs

theorem scalar_compression {v : H} (hv : T v ≠ 0) {a : G} (ha : a ∈ A) :
    ∃ z : ℂ, T * π a * T = z • T := by
  let L := innerSL ℂ (T v)
  have hn : L (T v) ≠ 0 := mt inner_self_eq_zero.mp hv
  refine ⟨(L (T v))⁻¹ * L (T (π a (T v))), ?_⟩
  ext1 x
  have he := DFunLike.congr_fun (extend_commutation π hu hi T (π a)
    (h.commute_insertion hs ha) (L.smulRight x)) v
  simp only [mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply, map_smul] at he
  rw [smul_apply, mul_smul, he, inv_smul_smul₀ hn]
  rfl

/-- Symmetric insertion of representatives forces finite rank. -/
theorem finite_range : ∃ W : Submodule ℂ H, FiniteDimensional ℂ W ∧ ∀ x, T x ∈ W := by
  classical
  by_cases hzero : ∀ x, T x = 0
  · exact ⟨⊥, inferInstance, fun x => by simp [hzero x]⟩
  push Not at hzero
  obtain ⟨v, hv⟩ := hzero
  let W := Submodule.span ℂ (Set.range fun d : D => π d.val (T v))
  have hw : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hmem (g : G) : T (π g (T v)) ∈ W := by
    obtain ⟨k, hk, a, ha, l, hl, rfl⟩ := h.factor g
    obtain ⟨z, hz⟩ := h.scalar_compression hu hi hs hv ha
    obtain ⟨t, ht⟩ := h.expansion _ (K.mul_mem hk hl)
    change (T * π (k * a * l) * T) v ∈ W
    rw [h.compression ha hk hl, hz, mul_smul_comm, ht, smul_apply, sum_apply]
    apply W.smul_mem
    apply W.sum_mem
    intro d _
    rw [smul_apply]
    exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self d))
  let U := Submodule.span ℂ (Set.range fun g : G => π g (T v))
  have hd : Dense (U : Set H) := by
    apply FormalAdjointCommutant.dense_of_invariant π hi
    · intro g
      change U ≤ U.comap (π g).toLinearMap
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span (Set.mem_range.mpr ⟨g * k, by rw [map_mul]; rfl⟩)
    · have hv' : T v ∈ U := Submodule.subset_span (Set.mem_range.mpr ⟨1, by simp⟩)
      intro e
      rw [e] at hv'
      exact hv (by simpa using hv')
  have he : U ≤ W.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact hmem g
  refine ⟨W, hw, fun x => ?_⟩
  exact (W.closed_of_finiteDimensional.closure_subset_iff.mpr (Set.Subset.refl _))
    (map_mem_closure T.continuous (hd x) fun _ h' => he h')

theorem traceClass : IsTraceClass T := by
  obtain ⟨W, hW, hmem⟩ := h.finite_range hu hi hs
  exact isTraceClass_of_range_le W T hmem

end KPTraceFiniteType
end Langlands.KazhdanPatterson
