import Langlands.Endoscopy.Generic.PrincipalRegular

/-! # Comparing the regular terms of the principal identity -/

namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis Filter

private theorem regularCoeffs_ext {X J : Type*} [TopologicalSpace X] [Fintype J]
    (v : J → Distribution X) (hv : LinearIndependent ℂ v) (b b' : J → ℂ)
    (h : ∀ x, ∑ j, b j * v j x = ∑ j, b' j * v j x) : ∀ j, b j = b' j := by
  apply Fintype.linearIndependent_iffₛ.mp hv b b'
  apply LinearMap.ext
  intro x
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h x

theorem principalRegular : PrincipalRegularStatement := by
  intro C S P packet L G H _ _ R D T X Y _ _ O _ J _ A B c b d z a
    hR hE hD hT hA hB hAdj hTr j
  have matchEq (f h) (hm : R.Matches f h) : D f = T h :=
    (hR.1 f).symm.trans ((hE _ _ hm).trans (hR.2 f h hm))
  have const (k : J) : b k = b j := by
    obtain ⟨e, τ, he, hτ, hz⟩ := hAdj k j
    have eq : ∀ i, b (e.symm i) = b i := by
      apply regularCoeffs_ext B.regular hB (fun i => b (e.symm i)) b
      intro y
      have hEv : (fun n => T (B.chart n (τ y))) =ᶠ[atTop] (fun n => T (B.chart n y)) := by
        filter_upwards [hz y] with n hn
        have h := matchEq _ _ hn
        rw [map_zero, map_sub] at h
        exact sub_eq_zero.mp h.symm
      have hLim := tendsto_nhds_unique ((hT (τ y)).congr' hEv) (hT y)
      rw [← Equiv.sum_comp e (fun i => b (e.symm i) * B.regular i y)]
      simpa only [hτ, Equiv.symm_apply_apply] using hLim
    simpa only [Equiv.symm_apply_apply, he] using (show b k = b (e k) from by
      simpa only [Equiv.symm_apply_apply] using eq (e k))
  obtain ⟨hd, hz, ha, htrans⟩ := hTr
  have coeff : ∀ r, c r = b j * (z * d) * a r := by
    apply regularCoeffs_ext A.regular hA c (fun r => b j * (z * d) * a r)
    intro x
    obtain ⟨y, hm, hy⟩ := htrans x
    have hEv : (fun n => D (A.chart n x)) =ᶠ[atTop] (fun n => T (B.chart n y)) :=
      hm.mono fun _ hn => matchEq _ _ hn
    rw [tendsto_nhds_unique ((hD x).congr' hEv) (hT y)]
    calc
      _ = b j * ∑ k, B.regular k y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => congrArg (· * B.regular k y) (const k)
      _ = _ := by rw [hy, ← mul_assoc, Finset.mul_sum]; simp only [mul_assoc]
  refine ⟨coeff, ?_⟩
  rintro ⟨r, hr⟩
  rw [coeff r, norm_mul, norm_mul, norm_mul, hz, ha, Complex.norm_real,
    Real.norm_of_nonneg hd.le, one_mul, mul_one] at hr
  exact mul_right_cancel₀ hd.ne' (hr.trans (one_mul d).symm)

end Langlands.Endoscopy.Generic
