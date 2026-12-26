import Langlands.Stabilization.Local.EndoscopicPeriods
import Langlands.Stabilization.Local.EndoscopicSpectrumProof
import Langlands.Stabilization.Local.LatticeDescentProof
import Langlands.Stabilization.Geometric.LocalAlmostEpsilon
import Langlands.Endoscopy.SimultaneousTransferQuotient

/-! # Comparison of elliptic spectra by height slices -/

noncomputable section
open Classical Complex

namespace Langlands.Stabilization.Local.EndoscopicSpectrum
open Spectral Schwartz Endoscopy.SimultaneousTransfer LatticeDescent

universe u v w t r s
variable {V : Type v} [AddCommGroup V] [Module ℝ V] {Λ Γ : AddSubgroup V}

theorem imag_add (a b : V →ₗ[ℝ] ℝ) : imag (a+b) = imag a + imag b := by
  ext1 x
  change I * ((a x + b x : ℝ) : ℂ) = I * (a x : ℂ) + I * (b x : ℂ)
  rw [ofReal_add, mul_add]

theorem contour_zero (t : RealTorus Λ) : contour 0 t = point Λ (imag t.out) := by
  simp only [contour, LinearMap.comp_zero, zero_add, imag]

theorem contour_zero_mk (Λ : AddSubgroup V) (μ : V →ₗ[ℝ] ℝ) :
    contour 0 (QuotientAddGroup.mk μ : RealTorus Λ) = point Λ (imag μ) := by
  let t : RealTorus Λ := QuotientAddGroup.mk μ
  have he : (QuotientAddGroup.mk t.out : RealTorus Λ) = QuotientAddGroup.mk μ := Quotient.out_eq t
  have h : t.out - μ ∈ periods Λ := QuotientAddGroup.eq_iff_sub_mem.mp he
  have hp := point_shift (imag μ) h
  rw [← imag_add, add_sub_cancel] at hp
  exact (contour_zero t).trans hp

theorem contour_zero_injective : Function.Injective (contour (Λ := Λ) 0) := by
  intro t s h
  rw [contour_zero, contour_zero] at h
  have he : t.out - s.out ∈ periods Λ := by
    intro x
    obtain ⟨n,hn⟩ := ((affineRational.{v,0}.1 Λ).2.1 _ _).mp h x
    change I * (t.out x : ℂ) - I * (s.out x : ℂ) = _ at hn
    refine ⟨n, ?_⟩
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ I_ne_zero
    rw [LinearMap.sub_apply, ofReal_sub, mul_sub, hn]
    push_cast
    ring
  have eq : (QuotientAddGroup.mk t.out : RealTorus Λ) = QuotientAddGroup.mk s.out :=
    QuotientAddGroup.eq_iff_sub_mem.mpr he
  exact (Quotient.out_eq t).symm.trans (eq.trans (Quotient.out_eq s))

theorem project_imag {b : RealTorus Λ → ℂ} {f : Torus Γ → ℂ}
    (h : ∀ μ, b (QuotientAddGroup.mk μ) = lift f (imag μ))
    (qs : List (Step Λ)) (μ : V →ₗ[ℝ] ℝ) :
    project qs (lift f) (imag μ) = b (QuotientAddGroup.mk μ) := by
  induction qs generalizing μ with
  | nil => exact (h μ).symm
  | cons q qs ih =>
    have eq : (QuotientAddGroup.mk (μ + q.μ) : RealTorus Λ) = QuotientAddGroup.mk μ := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      rw [add_sub_cancel_left]
      exact q.mem
    simp only [project]
    rw [← imag_add, ih, ih, eq, div_eq_iff (sub_ne_zero.mpr (Ne.symm q.ne))]
    ring

theorem interpolate (b : RealTorus Λ → ℂ) {K : List (↥Λ × ℂ)} {g : Torus Λ → ℂ}
    (h : ∀ t, denominator K (contour 0 t) ≠ 0 → b t * denominator K (contour 0 t) = g (contour 0 t)) :
    ∃ F : Torus Λ → ℂ, b = imaginaryRestriction F ∧
      ∀ z, denominator K z ≠ 0 → F z * denominator K z = g z := by
  let a := Function.extend (contour (Λ := Λ) 0) b 0
  refine ⟨fun z => if denominator K z = 0 then a z else g z / denominator K z, ?_, ?_⟩
  · funext t
    simp only [imaginaryRestriction]
    split_ifs with ht
    · exact (contour_zero_injective.extend_apply b 0 t).symm
    exact (eq_div_iff ht).mpr (h t ht)
  · intro z hz
    simp only [ite_eq_right hz, div_mul_cancel₀ _ hz]

theorem series_ambient {c : V → ℂ} (hc : ∀ x ∉ Λ, c x = 0) (μ : V →ₗ[ℝ] ℝ) :
    series (fun x : Λ => c x) (QuotientAddGroup.mk μ) = ∑' x : V, exp ((μ x : ℂ) * I) * c x := by
  simp only [series, phase_mk]
  refine tsum_subtype_eq_of_support_subset (s := (Λ : Set V))
    (f := fun x => exp ((μ x : ℂ) * I) * c x) ?_
  intro x hx
  by_contra hn
  exact hx (by simp [hc x hn])

theorem restriction : RestrictionStatement.{v} := by
  rintro V _ _ Λ Γ full hm κ coroot c hc hd ⟨rapid,f,⟨L,hL,hf⟩,he⟩
  have eq : ∀ μ : V →ₗ[ℝ] ℝ, series (fun x : Λ => c x) (QuotientAddGroup.mk μ) =
      series (fun x : Γ => c x) (QuotientAddGroup.mk μ) := fun μ =>
    (series_ambient hc μ).trans (series_ambient hd μ).symm
  refine ⟨⟨?_,?_⟩, eq⟩
  · intro l N
    obtain ⟨C,hC⟩ := rapid l N
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x.val ∈ Γ
    · exact (hC ⟨x.val,hx⟩).trans (le_max_left _ _)
    simp [hd _ hx]
  obtain ⟨K,hK,_,_,qs,g,hg,hq⟩ := latticeDescent full hm coroot L f hL hf
  have h : ∀ μ, series (fun x : Λ => c x) (QuotientAddGroup.mk μ) = lift f (imag μ) := by
    intro μ
    rw [eq, he, imaginaryRestriction, contour_zero_mk]
    rfl
  obtain ⟨F,hF,hF'⟩ := interpolate (fun t => series (fun x : Λ => c x) t) (K := K) (g := g) (by
    intro t
    obtain ⟨μ,rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [contour_zero_mk, ← project_imag h qs]
    exact hq (imag μ))
  exact ⟨F,⟨K,hK,g,hg,hF'⟩,hF⟩

theorem elliptic (fourier : FourierSeriesStatement.{v}) : EllipticStatement.{u,v,w,t,r,s} := by
  intro M _ D _ P X _ _ Φ θ hr Λ Γ full hm ht κ coroot T π hT x hs hg
  have hz : ∀ e y, y ∉ Λ → Φ x y (D.top e) = 0 := by
    intro e y hy
    have h : M.orb.component y (θ x) = 0 := by
      apply (orbitalQuotient M.orb.compact).2
      intro i
      have hne : M.orb.ht i ≠ y := fun h => hy (h ▸ ht i)
      simp [Geometric.eval_component, HeightChart.point, hne]
    rw [← hr x y e]
    change P.T (P.coord (M.orb.component y (θ x))) e = 0
    rw [h, map_zero, map_zero]
    rfl
  let c (e : D.E) (y : M.A) := π e (Φ x y (D.top e))
  let b (e : D.E) (y : Λ) := c e y
  have good (e : D.E) := restriction full (hm e) coroot (c e)
    (fun y hy => by simp [c,hz e y hy]) (fun y hy => by simp [c,hs e y hy]) (hg e)
  have eq : (fun y : Λ => T (M.orb.component y (θ x))) = ∑ e, b e := by
    funext y
    rw [Finset.sum_apply,hT]
    exact Finset.sum_congr rfl fun e _ => congrArg (π e) (hr x y e)
  refine ⟨hz, ?_, ?_⟩
  · rw [eq]
    exact (sequences fourier full coroot).sum_mem fun e _ => (good e).1
  intro μ
  rw [eq]
  let z : RealTorus Λ := QuotientAddGroup.mk μ
  calc
    _ = ∑ e, series (b e) z := by
      simp only [series, Finset.sum_apply, Finset.mul_sum]
      exact Summable.tsum_finsetSum (f := fun e y => phase y z * b e y)
        (fun e _ => rapid_summable fourier full (good e).1.1 z)
    _ = _ := Finset.sum_congr rfl fun e _ => (good e).2 μ

theorem endoscopicPeriods : EndoscopicPeriodsStatement.{u,v,w,t,r,s} := ⟨restriction, elliptic⟩

end Langlands.Stabilization.Local.EndoscopicSpectrum
