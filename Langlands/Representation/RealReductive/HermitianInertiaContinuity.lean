import Langlands.Representation.RealReductive.HermitianInertia

/-! # Constancy of inertia in a family of Hermitian forms -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Module Filter
open scoped ComplexConjugate

section Gram

variable {I : Type*} [Fintype I] (a : ℝ)

/-- Strict positivity of the scaled quadratic expression on the coordinate unit sphere. -/
def DefiniteGram (M : I → I → ℂ) : Prop :=
  ∀ c : I → ℂ, ‖c‖ = 1 → 0 < a * (∑ i, ∑ j, c i * (conj (c j) * M i j)).re

set_option maxHeartbeats 800000 in
theorem isOpen_definiteGram : IsOpen {M : I → I → ℂ | DefiniteGram a M} := by
  let S := Metric.sphere (0 : I → ℂ) 1
  let f : (I → I → ℂ) × (I → ℂ) → ℝ := fun z =>
    a * (∑ i, ∑ j, z.2 i * (conj (z.2 j) * z.1 i j)).re
  have hf : Continuous f := by unfold f; fun_prop
  apply isOpen_iff_mem_nhds.mpr
  intro M hM
  have h : {M} ×ˢ S ⊆ {z | 0 < f z} := by
    rintro ⟨N, c⟩ ⟨hN, hc⟩
    obtain rfl : N = M := hN
    exact hM c (by simpa [S, Metric.mem_sphere] using hc)
  obtain ⟨U, T, hu, _, hU, hT, hs⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_lt continuous_const hf) h
  apply Filter.mem_of_superset (hu.mem_nhds (hU (Set.mem_singleton M)))
  exact fun N hn c hc => hs (show (N, c) ∈ U ×ˢ T from
    ⟨hn, hT (by simpa [Metric.mem_sphere] using hc)⟩)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (v : I → V)

private theorem gram_eval (c : I → ℂ) :
    B (Fintype.linearCombination ℂ v c) (Fintype.linearCombination ℂ v c) =
      ∑ i, ∑ j, c i * (conj (c j) * B (v i) (v j)) := by
  simp only [Fintype.linearCombination_apply, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem positiveBound_of_definiteGram (hg : DefiniteGram a (fun i j => B (v i) (v j))) (n : ℤ)
    (hd : n ≤ 2 * (Fintype.card I : ℤ) - finrank ℂ V) :
    PositiveBound (fun x => a * (B x x).re) n := by
  let T := Fintype.linearCombination ℂ v
  have hp (c) (hc : c ≠ 0) : 0 < a * (B (T c) (T c)).re := by
    let r : ℂ := (‖c‖ : ℂ)⁻¹
    have h := hg (r • c) (norm_smul_inv_norm hc)
    rw [← gram_eval, map_smul (Fintype.linearCombination ℂ v), map_smul B,
      LinearMap.smul_apply, map_smulₛₗ,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.mul_conj, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_left_comm] at h
    exact pos_of_mul_pos_right h (Complex.normSq_nonneg _)
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c h
    by_contra hc
    have h' := hp c hc
    simp [h] at h'
  refine ⟨LinearMap.range T, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩ h
    exact hp c (fun hc => h (by rw [hc, map_zero]))
  · rw [← (LinearEquiv.ofInjective T hi).finrank_eq, finrank_pi]
    exact hd

end Gram

section Family

variable {X : Type*} [TopologicalSpace X] {V : X → Type*}
    [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)] [∀ t, FiniteDimensional ℂ (V t)]
    (B : ∀ t, V t →ₗ[ℂ] V t →ₗ⋆[ℂ] ℂ)
    (S : Submodule ℂ (∀ t, V t)) (hs : ∀ t (v : V t), ∃ s ∈ S, s t = v)
    (hc : ∀ s ∈ S, ∀ u ∈ S, Continuous fun t => B t (s t) (u t))
    (hd : ∀ t u, finrank ℂ (V t) = finrank ℂ (V u))

include hs hc hd in
theorem isOpen_positiveBound (a : ℝ) (n : ℤ) :
    IsOpen {t | PositiveBound (fun v => a * (B t v v).re) n} := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨U, hu, hn⟩
  let b := Module.finBasis ℂ U
  let v := fun i => (b i).val
  choose s hs' he using fun i => hs t (v i)
  let M := fun (t : X) i j => B t (s i t) (s j t)
  have hM : Continuous M := continuous_pi fun i => continuous_pi fun j => hc _ (hs' i) _ (hs' j)
  have h : DefiniteGram a (M t) := by
    intro c hc
    simp only [M, he, ← gram_eval]
    have hi : LinearIndependent ℂ v := b.linearIndependent.map' U.subtype U.ker_subtype
    apply hu
    · rw [Fintype.linearCombination_apply]
      exact U.sum_mem fun i _ => U.smul_mem _ (b i).property
    · intro he'
      rw [Fintype.linearCombination_apply] at he'
      have hz : c = 0 := funext (Fintype.linearIndependent_iff.mp hi c he')
      simp [hz] at hc
  filter_upwards [hM.continuousAt (isOpen_definiteGram a |>.mem_nhds h)] with u hgu
  exact positiveBound_of_definiteGram a (B u) (fun i => s i u) hgu n
    (by simpa only [Fintype.card_fin, hd u t] using hn)

include hs hc hd in
theorem isOpen_inertia (n : ℤ) : IsOpen {t | HasInertia (B t) n} := by
  have hp := isOpen_positiveBound B S hs hc hd 1 n
  have hn := isOpen_positiveBound B S hs hc hd (-1) (-n)
  simp only [one_mul, neg_one_mul] at hp hn
  exact hp.inter hn

include hs hc hd in
theorem inertia_constant [PreconnectedSpace X]
    (hh : ∀ t x y, conj (B t x y) = B t y x)
    (hn : ∀ t x, (∀ y, B t x y = 0) → x = 0)
    (n : ℤ) (he : ∃ t, HasInertia (B t) n) (u : X) : HasInertia (B u) n := by
  have h : IsClopen {t | HasInertia (B t) n} := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_), isOpen_inertia B S hs hc hd n⟩
    intro t ht
    obtain ⟨m, hm⟩ := exists_inertia (B t) (hh t) (hn t)
    filter_upwards [(isOpen_inertia B S hs hc hd m).mem_nhds hm] with v hv
    exact fun h => ht (show HasInertia (B t) n from (HasInertia.unique hv h) ▸ hm)
  exact Set.eq_univ_iff_forall.mp (h.eq_univ he) u

end Family
end Langlands.RealReductive.Zuckerman
