import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Openness of the projection of a complex monic root locus -/

open Filter Set Polynomial
open scoped Topology

namespace Langlands.Analysis

private theorem exists_nearby_root_of_norm_eval_lt (p : Polynomial ℂ) (hp : p.Monic)
    (t : ℂ) {r : ℝ} (hr : 0 < r) (ht : ‖p.eval t‖ < r ^ p.natDegree) :
    ∃ z, p.IsRoot z ∧ ‖t - z‖ < r := by
  have hs := IsAlgClosed.splits p
  by_contra! h
  have hprod := Multiset.prod_map_le_prod_map₀ (fun _ : ℂ => r) (fun z => ‖t - z‖)
    (fun _ _ => hr.le) (fun z hz => h z (Polynomial.isRoot_of_mem_roots hz))
  simp only [Multiset.map_const', Multiset.prod_replicate, ← hs.natDegree_eq_card_roots] at hprod
  have heval : ‖p.eval t‖ = (p.roots.map (fun z => ‖t - z‖)).prod := by
    rw [hs.eval_eq_prod_roots_of_monic hp]
    change ‖(p.roots.map (fun z => t - z)).prod‖ =
      (p.roots.map (fun z => NormedField.toMulRingNorm ℂ (t - z))).prod
    rw [p.roots.prod_hom' (NormedField.toMulRingNorm ℂ) (fun z => t - z)]
    rfl
  exact (not_lt_of_ge (heval ▸ hprod)) ht

/-- In a continuous family of monic complex polynomials of fixed degree, the
projection of the root locus to the parameter space is open. -/
theorem isOpenMap_monicRootProjection {B : Type*} [TopologicalSpace B]
    (p : B → Polynomial ℂ) (d : ℕ) (hm : ∀ b, (p b).Monic)
    (hd : ∀ b, (p b).natDegree = d) (hc : ∀ t, Continuous fun b => (p b).eval t) :
    IsOpenMap (fun x : {x : B × ℂ // (p x.1).IsRoot x.2} => x.val.1) := by
  intro W hW
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨⟨⟨a, t⟩, ht⟩, hv, rfl⟩
  obtain ⟨U, hU, T, hT, hUT⟩ := mem_nhds_prod_iff.mp (hV.mem_nhds hv)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hT
  let N := {b : B | ‖(p b).eval t‖ < r ^ d}
  have hN : N ∈ 𝓝 a := by
    apply (isOpen_lt (hc t).norm continuous_const).mem_nhds
    change ‖(p a).eval t‖ < r ^ d
    rw [ht, norm_zero]
    exact pow_pos hr _
  apply Filter.mem_of_superset (inter_mem hU hN)
  rintro b ⟨hb, hbt⟩
  have hsmall : ‖(p b).eval t‖ < r ^ (p b).natDegree := by rw [hd]; exact hbt
  obtain ⟨z, hz, hh⟩ := exists_nearby_root_of_norm_eval_lt (p b) (hm b) t hr hsmall
  refine ⟨⟨(b, z), hz⟩, hUT ⟨hb, hball ?_⟩, rfl⟩
  simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hh

/-- The monic hypersurface defined by a complex polynomial in several
parameters projects openly to the affine space of parameters. -/
theorem isOpenMap_monicPolynomialRootProjection {ι : Type*}
    (p : Polynomial (MvPolynomial ι ℂ)) (hp : p.Monic) :
    IsOpenMap (fun x : {x : (ι → ℂ) × ℂ //
      (p.map (MvPolynomial.eval x.1)).IsRoot x.2} => x.val.1) := by
  apply isOpenMap_monicRootProjection _ p.natDegree
    (fun b => hp.map (MvPolynomial.eval b)) (fun b => hp.natDegree_map (MvPolynomial.eval b))
  intro t
  simp only [eval_eq_sum_range, hp.natDegree_map, coeff_map]
  exact continuous_finsetSum _ (fun i _ =>
    (MvPolynomial.continuous_eval (p.coeff i)).mul continuous_const)

end Langlands.Analysis
