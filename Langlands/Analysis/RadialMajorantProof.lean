import Langlands.Analysis.RadialMajorantStatement

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
namespace Langlands.Analysis

/-- Select finitely many detecting families on the compact set of unit
directions and parameters, and sum rescaled square-integrable bounds. -/
theorem radialMajorant : RadialMajorantStatement := by
  classical
  intro Q _ _ ν _ K _ _ E _ _ _ t w h
  let S := (univ : Set K) ×ˢ Metric.sphere (0 : E) 1
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hS : IsCompact S := isCompact_univ.prod (isCompact_sphere _ _)
  have hn (i : S) : i.val.2 ≠ 0 := by
    have hi : ‖i.val.2‖ = 1 := by simpa [Metric.mem_sphere] using i.property.2
    exact norm_ne_zero_iff.mp (hi ▸ one_ne_zero)
  choose s hs hne f b hf hm hb using fun i : S => h i.val.1 i.val.2 (hn i)
  let d (i : S) := ‖s i i.val.1 i.val.2‖ / 2
  have hd (i : S) : 0 < d i := half_pos (norm_pos_iff.mpr (hne i))
  let U (i : S) := {p : K × E | d i < ‖s i p.1 p.2‖}
  have ho (i : S) : IsOpen (U i) :=
    isOpen_lt continuous_const (((hs i).comp continuous_fst).clm_apply continuous_snd).norm
  have hc : S ⊆ ⋃ i, U i := fun p hp =>
    mem_iUnion.mpr ⟨⟨p, hp⟩, half_lt_self (norm_pos_iff.mpr (hne ⟨p, hp⟩))⟩
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover U ho hc
  let g (i : S) (x : Q) := (d i)⁻¹ * (‖b i‖ + ‖f i x‖)
  have hg (i : S) : MemLp (g i) 2 ν :=
    ((memLp_const ‖b i‖).add (hm i).norm).const_mul _
  have hp (i : S) (x : Q) : 0 ≤ g i x :=
    mul_nonneg (inv_nonneg.mpr (hd i).le) (by positivity)
  refine ⟨fun x => 1 + ∑ i ∈ T, g i x, ?_, ?_, ?_⟩
  · exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_const.add (hf i).norm))
  · exact ((memLp_const (1 : ℝ)).add (memLp_finsetSum T (fun i _ => hg i))).integrable_sq
  intro x
  apply add_le_add_right
  by_cases hx : w x = 0
  · rw [hx, norm_zero]
    exact Finset.sum_nonneg fun i _ => hp i x
  have hw : (t x, (‖w x‖ : ℂ)⁻¹ • w x) ∈ S :=
    ⟨mem_univ _, by simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜 := ℂ) hx⟩
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (hT hw)
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => g j x) (fun j _ => hp j x) hi)
  change d i < ‖s i (t x) ((‖w x‖ : ℂ)⁻¹ • w x)‖ at hi'
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    lt_inv_mul_iff₀ (norm_pos_iff.mpr hx), mul_comm] at hi'
  exact (le_inv_mul_iff₀ (hd i)).mpr (hi'.le.trans ((hb i x).trans
    (add_le_add_left (le_abs_self _) _)))

end Langlands.Analysis
