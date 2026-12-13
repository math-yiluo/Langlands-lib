import Langlands.Analysis.RayleighWordBound

/-! # Constructing the unit filter from eigenvectors -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis.RayleighSystem

open Filter Topology
open scoped RealInnerProductSpace

variable {N ι V H W : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {D : RayleighSystem N ι V H}

section Pairing
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The failure of symmetry in the auxiliary pairing is bounded by the
product of the two norms times a fixed error coefficient. -/
def AlmostSymmetric (D : RayleighSystem N ι V H) (n : N) (J : V →ₗ[ℝ] U) (c : ℝ) : Prop :=
  ∀ i u v, |⟪J (D.op i n u), J v⟫ - ⟪J u, J (D.op i n v)⟫| ≤ c * ‖J u‖ * ‖J v‖

theorem AlmostSymmetric.energyBound [Fintype ι] {n : N} {J : V →ₗ[ℝ] U} {c : ℝ}
    (h : D.AlmostSymmetric n J c) (hc : 0 ≤ c) (hsmall : Fintype.card ι * c ≤ 1) :
    D.EnergyBound n J := by
  intro u M hM i
  have hM₀ := (norm_nonneg _).trans (hM i)
  calc
    _ ≤ ∑ j, ‖J (D.op j n u)‖ ^ 2 := Finset.single_le_sum (f := fun j => ‖J (D.op j n u)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    _ ≤ ∑ j, (⟪J u, J (D.op j n (D.op j n u))⟫ + c * ‖J u‖ * M) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← real_inner_self_eq_norm_sq, add_comm, ← sub_le_iff_le_add]
      exact (le_abs_self _).trans ((h j u (D.op j n u)).trans
        (mul_le_mul_of_nonneg_left (hM j) (by positivity)))
    _ = ⟪J u, J (D.laplace n u)⟫ + (Fintype.card ι * c) * (‖J u‖ * M) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        laplace, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, inner_sum, mul_assoc]
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (real_inner_le_norm _ _) (mul_le_of_le_one_left (by positivity) hsmall)

end Pairing

variable [Fintype ι] {P : Filter N} {L : N → V →ₗ[ℝ] W} {v : N → V} {b δ : N → ℝ}

/-- Unit eigenvectors at energy tending to one with shrinking brackets and
vanishing auxiliary test satisfy all the word constraints of the unit filter. -/
theorem tendsto_unitFilter_of_eigenvectors
    (hu : ∀ᶠ n in P, ‖D.incl (v n)‖ = 1)
    (hb : Tendsto b P (𝓝 1)) (hv : ∀ᶠ n in P, D.laplace n (v n) = b n • v n)
    (hδ : Tendsto δ P (𝓝 0)) (hc : ∀ᶠ n in P, D.BracketBound n D.incl (δ n))
    (hc' : ∀ᶠ n in P, D.BracketBound n (L n) (δ n))
    (he : ∀ᶠ n in P, D.EnergyBound n (L n)) (hl : Tendsto (fun n => L n (v n)) P (𝓝 0)) :
    Tendsto (fun n => (n, v n)) P (D.unitFilter P L) := by
  have hb' : ∀ᶠ n in P, |b n| ≤ 2 := hb.abs.eventually (ge_mem_nhds (by norm_num))
  have hδ' : ∀ᶠ n in P, δ n ≤ 1 := hδ.eventually (ge_mem_nhds zero_lt_one)
  let C := wordFactor (Fintype.card ι)
  have hbound : ∀ᶠ n in P, ∀ m l, List.length l ≤ m → ‖D.incl (D.word n l (v n))‖ ≤ C m := by
    filter_upwards [hu, hb', hv, hc, hδ'] with n hn hn' hnv hnc hnd
    intro m l hml
    simpa only [hn, mul_one] using hnc.norm_word_le hnd (D.energyBound_incl n) (v n) hn' hnv m l hml
  apply tendsto_unitFilter.mpr
  refine ⟨tendsto_id, ?_, tendsto_wordKernel.mpr ?_, tendsto_wordKernel.mpr ?_, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [hu] with n hn
    simp [hn]
  · intro w
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := hl.norm.const_mul (C w.length)
    rw [norm_zero, mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [hb', hv, hc', he, hδ'] with n hn hnv hnc hne hnd
    exact hnc.norm_word_le hnd hne (v n) hn hnv w.length w le_rfl
  · intro w
    let m := w.length + 1
    have ht := (hδ.mul_const (C m)).const_mul ((Fintype.card ι : ℝ) * (2 * w.length))
    rw [zero_mul, mul_zero] at ht
    have hs := ((hb.sub_const 1).abs.mul_const (C m))
    rw [sub_self, abs_zero, zero_mul] at hs
    have hlim := ht.add hs
    rw [add_zero] at hlim
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hv, hc, hbound] with n hnv hnc hnb
    have h₁ := hnc.laplace (v n) w (C m) (hnb m)
    rw [hnv, map_smul, ← mul_assoc (Fintype.card ι : ℝ)] at h₁
    let u := D.word n w (v n)
    change ‖D.incl (D.laplace n u - u)‖ ≤ _
    rw [show D.laplace n u - u = (D.laplace n u - b n • u) + (b n - 1) • u by
      rw [sub_smul, one_smul]; abel, map_add]
    refine (norm_add_le _ _).trans (add_le_add h₁ ?_)
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hnb m w (Nat.le_succ _)) (abs_nonneg _)
  · intro i j
    apply tendsto_wordKernel.mpr
    intro w
    have ht := hδ.mul_const (C (w.length+1))
    rw [zero_mul] at ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [hc, hbound] with n hnc hnb
    exact hnc (D.word n w (v n)) [] _ (fun k => hnb _ (k :: w) le_rfl) i j

end Langlands.Analysis.RayleighSystem
