import Langlands.Analysis.RectangleResidue
import Langlands.Analysis.Meromorphic.RootHyperplanePoles

/-! # The rectangle formula for a finite set of simple poles -/

noncomputable section

open Complex MeasureTheory Set
open scoped Interval Topology

set_option autoImplicit false

namespace Langlands.Analysis

open Classical in
/-- The residue at `p` of a holomorphic numerator over the product of the
linear factors indexed by `S`, when `p ∈ S`. -/
def simplePoleCoefficient (g : ℂ → ℂ) (S : Finset ℂ) (p : ℂ) : ℂ :=
  g p / ∏ v ∈ S.erase p, (p - v)

private theorem exists_differentiableOn_prod_sub_factor (S : Finset ℂ)
    {U : Set ℂ} (hU : ∀ p ∈ S, U ∈ 𝓝 p) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hz : ∀ p ∈ S, g p = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ ∀ z ∈ U, (∏ p ∈ S, (z - p)) * H z = g z := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty => exact ⟨g, hg, by simp⟩
  | insert p S hp ih =>
    have hp' : p ∈ insert p S := Finset.mem_insert_self p S
    have hd := (Complex.differentiableOn_dslope (hU p hp')).mpr hg
    have hsplit (z : ℂ) : (z - p) * dslope g p z = g z :=
      sub_smul_dslope_of_zero (hz p hp') z
    have hz' (v : ℂ) (hv : v ∈ S) : dslope g p v = 0 := by
      have he : v - p ≠ 0 := sub_ne_zero.mpr fun h => hp (h ▸ hv)
      exact (mul_eq_zero.mp ((hsplit v).trans (hz v (Finset.mem_insert_of_mem hv)))).resolve_left he
    obtain ⟨H, hH, heq⟩ := ih (fun v hv => hU v (Finset.mem_insert_of_mem hv)) hd hz'
    refine ⟨H, hH, fun z hzU => ?_⟩
    rw [Finset.prod_insert hp, mul_assoc, heq z hzU, hsplit z]

/-- The counterclockwise rectangle integral for a holomorphic numerator over
a product of distinct simple linear factors. All poles are strictly inside. -/
theorem rectangleBoundaryIntegral_div_prod_sub (S : Finset ℂ) (g : ℂ → ℂ) (z w : ℂ)
    (hgeom : ∀ p ∈ S, (z.re < p.re ∧ p.re < w.re) ∧ (z.im < p.im ∧ p.im < w.im))
    (hg : DifferentiableOn ℂ g (uIcc z.re w.re ×ℂ uIcc z.im w.im)) :
    rectangleBoundaryIntegral (fun s => g s / ∏ p ∈ S, (s - p)) z w =
      (2 * Real.pi : ℂ) * I * ∑ p ∈ S, simplePoleCoefficient g S p := by
  classical
  let Q : Set ℂ := uIcc z.re w.re ×ℂ uIcc z.im w.im
  let c := simplePoleCoefficient g S
  let L (s : ℂ) := ∑ p ∈ S, c p * ∏ v ∈ S.erase p, (s - v)
  have hL : Differentiable ℂ L := by
    apply Differentiable.fun_sum
    intro p _
    exact (Meromorphic.differentiable_finsetProd_apply (S.erase p) fun v _ =>
      differentiable_id.sub_const v).const_mul (c p)
  have hLp (p : ℂ) (hp : p ∈ S) : L p = g p := by
    unfold L
    rw [Finset.sum_eq_single p]
    · have hden : ∏ v ∈ S.erase p, (p - v) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun v hv => sub_ne_zero.mpr ?_
        exact (Finset.mem_erase.mp hv).1.symm
      exact div_mul_cancel₀ _ hden
    · intro v hv hne
      have hpv : p ∈ S.erase v := Finset.mem_erase.mpr ⟨hne.symm, hp⟩
      rw [Finset.prod_eq_zero hpv (sub_self p), mul_zero]
    · exact fun h => (h hp).elim
  have hQ (p : ℂ) (hp : p ∈ S) : Q ∈ 𝓝 p := by
    obtain ⟨hre, him⟩ := hgeom p hp
    refine Filter.mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
      (show p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im from ⟨hre, him⟩)) ?_
    intro u hu
    exact ⟨mem_uIcc_of_le hu.1.1.le hu.1.2.le, mem_uIcc_of_le hu.2.1.le hu.2.2.le⟩
  obtain ⟨H, hH, hHeq⟩ := exists_differentiableOn_prod_sub_factor S hQ
    (hg.sub hL.differentiableOn) (fun p hp => sub_eq_zero.mpr (hLp p hp).symm)
  have hsplit (s : ℂ) (hs : s ∈ Q) (hsep : ∀ p ∈ S, s ≠ p) :
      g s / (∏ p ∈ S, (s - p)) = H s + ∑ p ∈ S, c p * (s - p)⁻¹ := by
    have hg' := (sub_eq_iff_eq_add).mp (hHeq s hs).symm
    have hden : ∏ p ∈ S, (s - p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr (hsep p hp)
    rw [hg', add_div, mul_div_cancel_left₀ _ hden]
    unfold L
    rw [Finset.sum_div]
    apply congrArg (H s + ·)
    refine Finset.sum_congr rfl fun p hp => ?_
    have hrest : ∏ v ∈ S.erase p, (s - v) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v hv =>
      sub_ne_zero.mpr (hsep v (Finset.mem_of_mem_erase hv))
    rw [← Finset.mul_prod_erase S (fun v => s - v) hp]
    field_simp [hrest, sub_ne_zero.mpr (hsep p hp)]
  have hedge {a b : ℝ} (γ : ℝ → ℂ) (hγ : Continuous γ) (hmap : MapsTo γ (uIcc a b) Q)
      (hsep : ∀ t ∈ uIcc a b, ∀ p ∈ S, γ t ≠ p) :
      (∫ t in a..b, g (γ t) / ∏ p ∈ S, (γ t - p)) =
        (∫ t in a..b, H (γ t)) + ∑ p ∈ S, c p * ∫ t in a..b, (γ t - p)⁻¹ := by
    have hintH : IntervalIntegrable (fun t => H (γ t)) volume a b :=
      (hH.continuousOn.comp hγ.continuousOn hmap).intervalIntegrable
    have hint (p : ℂ) (hp : p ∈ S) : IntervalIntegrable (fun t => c p * (γ t - p)⁻¹) volume a b :=
      (((hγ.sub continuous_const).continuousOn.inv₀ fun t ht =>
        sub_ne_zero.mpr (hsep t ht p hp)).intervalIntegrable).const_mul _
    have hintSum : IntervalIntegrable (fun t => ∑ p ∈ S, c p * (γ t - p)⁻¹) volume a b := by
      convert IntervalIntegrable.sum S hint using 1
      funext t
      rw [Finset.sum_apply]
    calc
      _ = ∫ t in a..b, H (γ t) + ∑ p ∈ S, c p * (γ t - p)⁻¹ :=
        intervalIntegral.integral_congr fun t ht => hsplit (γ t) (hmap ht) (hsep t ht)
      _ = _ := by
        rw [intervalIntegral.integral_add hintH hintSum,
          intervalIntegral.integral_finsetSum hint]
        simp_rw [intervalIntegral.integral_const_mul]
  have hhor (y : ℝ) (hy : y ∈ uIcc z.im w.im) (hsep : ∀ p ∈ S, y ≠ p.im) :
      (∫ x : ℝ in z.re..w.re, g (x + y * I) / ∏ p ∈ S, (x + y * I - p)) =
        (∫ x : ℝ in z.re..w.re, H (x + y * I)) +
          ∑ p ∈ S, c p * ∫ x : ℝ in z.re..w.re, (x + y * I - p)⁻¹ := by
    refine hedge (fun x : ℝ => x + y * I) (by fun_prop) (fun x hx => ?_) (fun x _ p hp h => ?_)
    · exact Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simpa using hy⟩
    · exact hsep p hp (by simpa [Complex.add_im] using congrArg Complex.im h)
  have hvert (x : ℝ) (hx : x ∈ uIcc z.re w.re) (hsep : ∀ p ∈ S, x ≠ p.re) :
      (∫ y : ℝ in z.im..w.im, g (x + y * I) / ∏ p ∈ S, (x + y * I - p)) =
        (∫ y : ℝ in z.im..w.im, H (x + y * I)) +
          ∑ p ∈ S, c p * ∫ y : ℝ in z.im..w.im, (x + y * I - p)⁻¹ := by
    refine hedge (fun y : ℝ => x + y * I) (by fun_prop) (fun y hy => ?_) (fun y _ p hp h => ?_)
    · exact Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simpa using hy⟩
    · exact hsep p hp (by simpa [Complex.add_re] using congrArg Complex.re h)
  have hZero : rectangleBoundaryIntegral H z w = 0 := by
    simpa [rectangleBoundaryIntegral, smul_eq_mul] using
      integral_boundary_rect_eq_zero_of_differentiableOn H z w hH
  calc
    _ = rectangleBoundaryIntegral H z w +
        ∑ p ∈ S, c p * rectangleBoundaryIntegral (fun s => (s - p)⁻¹) z w := by
      unfold rectangleBoundaryIntegral
      rw [hhor z.im left_mem_uIcc (fun p hp => (hgeom p hp).2.1.ne),
        hhor w.im right_mem_uIcc (fun p hp => (hgeom p hp).2.2.ne'),
        hvert w.re right_mem_uIcc (fun p hp => (hgeom p hp).1.2.ne'),
        hvert z.re left_mem_uIcc (fun p hp => (hgeom p hp).1.1.ne)]
      simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [mul_left_comm I]
      ring
    _ = _ := by
      rw [hZero, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [rectangleBoundaryIntegral_inv_sub z w p (hgeom p hp).1 (hgeom p hp).2, mul_comm]

end Langlands.Analysis
