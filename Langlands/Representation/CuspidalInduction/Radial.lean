import Langlands.Representation.CuspidalInduction.Segments
import Mathlib.Analysis.Normed.Affine.AddTorsor
/-! A pathwise contraction estimate from the radial equality in small
neighborhoods. No a priori global Lipschitz or CAT(0) claim is used. -/
noncomputable section
namespace CuspidalInduction
open Filter Topology AffineMap
universe u v w

theorem radial_interval {T : Type v} [PseudoMetricSpace T] (p : ℝ → T) (c : ℝ)
    (near : ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ᶠ t in 𝓝[Set.Icc (0:ℝ) 1] r,
      dist (p t) (p r) ≤ |t-r| * c) : dist (p 1) (p 0) ≤ c := by
  let S := {r : ℝ | r ∈ Set.Icc (0:ℝ) 1 ∧ dist (p r) (p 0) ≤ r*c}
  have start : 0 ∈ S := ⟨⟨le_rfl,zero_le_one⟩,by simp⟩
  have bd : BddAbove S := ⟨1,fun _ h => h.1.2⟩
  let r := sSup S
  have hr : r ∈ closure S := csSup_mem_closure ⟨0,start⟩ bd
  have hi : r ∈ Set.Icc (0:ℝ) 1 := closure_minimal (fun _ h => h.1) isClosed_Icc hr
  have mem : dist (p r) (p 0) ≤ r*c := by
    have : (𝓝[S] r).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hr
    obtain ⟨t,ht,k⟩ := (eventually_mem_nhdsWithin.and
      ((near r hi).filter_mono (nhdsWithin_mono r (show S ⊆ Set.Icc (0:ℝ) 1
        from fun _ h => h.1)))).exists
    have le : t ≤ r := le_csSup bd ht
    rw [dist_comm,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr le)] at k
    exact (dist_triangle _ (p t) _).trans
      ((add_le_add k ht.2).trans_eq (by rw [sub_mul,sub_add_cancel]))
  have eq : r = 1 := by
    by_contra e
    have lt : r < 1 := lt_of_le_of_ne hi.2 e
    have sub : 𝓝[>] r ≤ 𝓝[Set.Icc (0:ℝ) 1] r := by
      apply le_inf nhdsWithin_le_nhds
      apply le_principal_iff.mpr
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds lt)]
        with t ht h using ⟨hi.1.trans (le_of_lt ht),le_of_lt h⟩
    obtain ⟨t,ht,hit,k⟩ := (eventually_mem_nhdsWithin.and
      ((eventually_mem_nhdsWithin.filter_mono sub).and ((near r hi).filter_mono sub))).exists
    have up : r < t := ht
    rw [abs_of_pos (sub_pos.mpr up)] at k
    have tS : t ∈ S := ⟨hit,(dist_triangle _ (p r) _).trans
      ((add_le_add k mem).trans_eq (by rw [sub_mul,sub_add_cancel]))⟩
    exact up.not_ge (le_csSup bd tS)
  rwa [eq,one_mul] at mem

theorem contract_vectors {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y z : E) {r : ℝ} (hr : 0 ≤ r) :
    dist (lineMap x y r) (lineMap x z r) = r * dist y z := by
  rw [dist_eq_norm,dist_eq_norm,lineMap_apply_module,lineMap_apply_module,
    add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]

end CuspidalInduction
