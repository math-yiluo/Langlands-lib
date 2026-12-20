import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Instances.Matrix
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Closed spectral conditions over an algebraically closed normed field -/

noncomputable section
open Topology Filter Polynomial

namespace Langlands.Endoscopy.Weighted.ToralDensity

variable {K : Type*} [NormedField K] [IsAlgClosed K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If every root avoids a ball, the characteristic polynomial at the center
has norm at least the radius raised to the size of the matrix. -/
private theorem eval_lower (M : Matrix ι ι K) {a : K} {r : ℝ} (hr : 0 < r)
    (h : ∀ z, M.charpoly.IsRoot z → r ≤ dist a z) :
    r ^ Fintype.card ι ≤ ‖M.charpoly.eval a‖ := by
  have hs := IsAlgClosed.splits M.charpoly
  have hm := M.charpoly_monic
  have hc : M.charpoly.roots.card = Fintype.card ι := by
    rw [← hs.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
  have hb : ∀ z ∈ M.charpoly.roots, r ≤ ‖a - z‖ := by
    intro z hz
    rw [← dist_eq_norm]
    exact h z ((mem_roots hm.ne_zero).mp hz)
  have hprod := Multiset.prod_map_le_prod_map₀ (fun _ => r) (fun z => ‖a - z‖)
    (fun _ _ => hr.le) hb
  rw [Multiset.map_const', hc, Multiset.prod_replicate] at hprod
  refine hprod.trans_eq ?_
  rw [hs.eval_eq_prod_roots_of_monic hm]
  exact M.charpoly.roots.prod_hom' (NormedField.toMulRingNorm K) (fun z : K => a - z)

/-- A closed condition on every eigenvalue is closed in the matrix topology. -/
theorem isClosed_spectrum {S : Set K} (hS : IsClosed S) :
    IsClosed {M : Matrix ι ι K | ∀ z, M.charpoly.IsRoot z → z ∈ S} := by
  apply isClosed_of_closure_subset
  intro M hM a ha
  by_contra h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hS.isOpen_compl.mem_nhds h)
  have hc : Continuous (fun B : Matrix ι ι K => ‖B.charpoly.eval a‖) := by
    simp_rw [Matrix.eval_charpoly]
    exact (continuous_const.sub continuous_id).matrix_det.norm
  have hu : ‖M.charpoly.eval a‖ < r ^ Fintype.card ι := by
    rw [ha.eq_zero, norm_zero]
    exact pow_pos hr _
  obtain ⟨B, hB, hlt⟩ := ((mem_closure_iff_frequently.mp hM).and_eventually
    (hc.continuousAt.eventually (gt_mem_nhds hu))).exists
  exact (eval_lower B hr fun z hz => le_of_not_gt fun hlt' =>
    hball (Metric.mem_ball.mpr (by rwa [dist_comm])) (hB z hz)).not_gt hlt

end Langlands.Endoscopy.Weighted.ToralDensity
