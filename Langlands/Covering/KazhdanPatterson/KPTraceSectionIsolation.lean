import Langlands.Covering.KazhdanPatterson.KPRegularIntegralWeights
import Langlands.Covering.KazhdanPatterson.KPCellInterpolation

/-! # Projection of summable section traces by integral domination -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open BaseChange
open scoped Classical

variable {r : ℕ} {I : Type} {m : Option I → Multiset (Fin (r+1) → ℂˣ)} {a q : Option I → ℂ}

/-- The source is indexed by `none`. Scalar translates of strict weights are allowed. -/
def HasKPSectionComparison (m : Option I → Multiset (Fin (r+1) → ℂˣ)) (a : Option I → ℂ) : Prop :=
  ∀ w : StrictWeight (r+1), HasSum (fun i => a (some i) * kpCellCharacterSum (m (some i)) w)
    (a none * kpCellCharacterSum (m none) w)

namespace HasKPSectionComparison

theorem mul_left (h : HasKPSectionComparison m a) (b : ℂ) :
    HasKPSectionComparison m (fun i => b * a i) := by
  intro w
  simpa only [mul_assoc] using (h w).mul_left b

theorem regular (h : HasKPSectionComparison m a) :
    HasKPRegularWeightComparison (fun _ => 1) m a := by
  intro w _
  simpa only [one_smul, kpCellCharacterSum] using h w

theorem finite_active (h : HasKPSectionComparison m a)
    (ha : ∀ i, ∃ k : ℕ, a (some i) = k) (hne : m none ≠ 0)
    {d : ℕ} (hm : ∀ i, (m i).card ≤ d) (hdom : ∀ i, q (some i) ≠ 0 → a (some i) ≠ 0) :
    {i | q i ≠ 0 ∧ m i ≠ 0}.Finite := by
  have hm' (i) : (m i).card ≤ d+1 := (hm i).trans (Nat.le_succ _)
  obtain ⟨N,t,hN,ht,hts⟩ := h.regular.clear_spectral_weights ha hne (Nat.succ_pos _) hm'
  apply ((hts.finite (Nat.succ_pos _) hm').insert none).subset
  rintro (_ | i) hi
  · exact Set.mem_insert _ _
  refine Set.mem_insert_of_mem _ ⟨?_, hi.2⟩
  have hn : (t (some i) : ℂ) ≠ 0 := by
    rw [ht]
    exact mul_ne_zero (hdom i hi.1) (by exact_mod_cast hN)
  exact fun h0 => hn (by rw [h0, Nat.cast_zero])

/-- Finite interpolation may be performed after restricting to the terms that
actually contribute. The resulting identity retains `HasSum`. -/
theorem hasSum_projection (h : HasKPSectionComparison m q)
    (hf : {i | q i ≠ 0 ∧ m i ≠ 0}.Finite) (z : Fin (r+1) → ℂˣ) :
    HasSum (fun i => q (some i) * kpCellProjection z (m (some i)))
      (q none * kpCellProjection z (m none)) := by
  let S := {i | q i ≠ 0 ∧ m i ≠ 0}
  let U := ⋃ i ∈ S, {x | x ∈ m i}
  have hu : U.Finite := hf.biUnion fun i _ =>
    (m i).toFinset.finite_toSet.subset fun _ hx => Multiset.mem_toFinset.mpr hx
  obtain ⟨b, hb⟩ := exists_kpCellInterpolation hu z
  have eval (i : Option I) :
      ∑ w ∈ b.support, b w * (q i * kpCellCharacterSum (m i) w) =
        q i * kpCellProjection z (m i) := by
    by_cases hi : q i = 0
    · simp [hi]
    by_cases hm : m i = 0
    · simp [hm, kpCellCharacterSum, kpCellProjection]
    have hs : i ∈ S := ⟨hi,hm⟩
    simp_rw [mul_left_comm _ (q i), ← Finset.mul_sum,
      hb (m i) (fun _ hx => Set.mem_biUnion hs hx)]
  have hh : HasSum (fun i => ∑ w ∈ b.support, b w * (q (some i) * kpCellCharacterSum (m (some i)) w))
      (∑ w ∈ b.support, b w * (q none * kpCellCharacterSum (m none) w)) :=
    hasSum_sum fun w _ => (h w).mul_left (b w)
  simpa only [eval] using hh

end HasKPSectionComparison

/-- Integral domination isolates the normalized multiplicity of any tuple
without requiring full Weyl multisets for the spherical terms. -/
def KPTraceSectionIsolationStatement : Prop :=
  ∀ {r : ℕ} {I : Type} {m : Option I → Multiset (Fin (r+1) → ℂˣ)} {a q : Option I → ℂ},
    HasKPSectionComparison m a → (∀ i, ∃ k : ℕ, a (some i) = k) → m none ≠ 0 →
    ∀ {d : ℕ}, (∀ i, (m i).card ≤ d) → HasKPSectionComparison m q →
    (∀ i, q (some i) ≠ 0 → a (some i) ≠ 0) →
    {i | q i ≠ 0 ∧ m i ≠ 0}.Finite ∧ ∀ z : Fin (r+1) → ℂˣ,
      HasSum (fun i => q (some i) * kpCellProjection z (m (some i)))
        (q none * kpCellProjection z (m none))

theorem kpTraceSectionIsolation : KPTraceSectionIsolationStatement := by
  intro r I m a q h ha hne d hm hq hdom
  have hf := h.finite_active ha hne hm hdom
  exact ⟨hf,hq.hasSum_projection hf⟩

end Langlands.KazhdanPatterson
