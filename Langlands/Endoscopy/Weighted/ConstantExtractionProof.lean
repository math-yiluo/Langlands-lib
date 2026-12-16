import Langlands.Endoscopy.Weighted.LogGerm

/-! # Comparing constant terms of logarithmic expansions -/

open Filter Topology

namespace Langlands.Endoscopy.Weighted.LogGerm

universe u

private theorem equivalent_sub_zero {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
    {d : Torus F I → ℝ} {f g u v : Torus F I → ℂ} (hd : IsRadius d)
    (hfu : Equivalent S d f u) (hgv : Equivalent S d g v) (hfg : GenericEq S f g) :
    Equivalent S d (u - v) 0 := by
  obtain ⟨r, hr, hf⟩ := hfu
  obtain ⟨s, hs, hg⟩ := hgv
  have hmin := lt_min hr hs
  refine ⟨min r s, hmin, ?_⟩
  intro t ht
  obtain ⟨A, hA, hfa⟩ := hf t ht
  obtain ⟨B, hB, hga⟩ := hg t ht
  refine ⟨B + A, add_pos hB hA, ?_⟩
  filter_upwards [hfa, hga, hfg, hd.2.eventually (gt_mem_nhds zero_lt_one)] with a ha hb he hsmall
  intro hdom
  have hgen : ∀ α ∈ S, eval α a ≠ 1 := by
    intro α hα hwall
    have h := hdom α hα
    rw [hwall, Units.val_one, sub_self, map_zero] at h
    exact (mul_nonneg ht.le (hd.1 a)).not_gt h
  have hsub : ((u - v) - 0) a = (g - v) a - (f - u) a := by
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, he hgen, sub_sub_sub_cancel_left]
  rw [hsub, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ((hb hdom).trans ?_) ((ha hdom).trans ?_))
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' (hd.1 a) hsmall.le hmin.le (min_le_right r s)) hB.le
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' (hd.1 a) hsmall.le hmin.le (min_le_left r s)) hA.le

/-- Equality in general position determines the constant of an expansion under
uniqueness modulo errors and separation of constants. -/
theorem constantExtraction : ConstantExtractionStatement.{u} := by
  intro F _ _ _ _ _ I _ S d hd huniq hsep f g c e hf hg hfg
  obtain ⟨u, ⟨p, hp, hu⟩, hfu⟩ := hf
  obtain ⟨v, ⟨q, hq, hv⟩, hgv⟩ := hg
  have hpos := (positiveSpan F S).sub_mem hq hp
  have hinc : positiveSpan F S ≤ logSpan F S :=
    Submodule.span_mono (Set.subset_insert 1 _)
  have hone : (1 : Torus F I → ℂ) ∈ logSpan F S :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hlog : IsLogGerm S (u - v) := by
    refine ⟨(c - e) • (1 : Torus F I → ℂ) - (q - p),
      (logSpan F S).sub_mem ((logSpan F S).smul_mem _ hone) (hinc hpos), ?_⟩
    filter_upwards [hu, hv] with a h₁ h₂ hgen
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, h₁ hgen, h₂ hgen]
    rw [add_sub_add_comm, sub_eq_add_neg (c - e), neg_sub]
  have hz := huniq (u - v) hlog (equivalent_sub_zero hd hfu hgv hfg)
  refine sub_eq_zero.mp (hsep (c - e) (q - p) hpos ?_)
  filter_upwards [hu, hv, hz] with a h₁ h₂ h₀ hgen
  have heq : u a = v a := sub_eq_zero.mp (h₀ hgen)
  rw [h₁ hgen, h₂ hgen] at heq
  exact sub_eq_sub_iff_add_eq_add.mpr (heq.trans (add_comm e (q a)))

end Langlands.Endoscopy.Weighted.LogGerm
