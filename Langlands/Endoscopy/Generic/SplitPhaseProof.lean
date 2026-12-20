import Langlands.Endoscopy.Generic.SplitPhase
import Langlands.Endoscopy.Generic.CompactFiberProof
import Langlands.Representation.Clifford.RestrictionHomCount

/-! # Finite character orthogonality in the mass of a twisted lift -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Hecke.TestFunction
open scoped Classical

universe g h r s

namespace SplitPhase

private theorem average {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (J : OpenSubgroup G) (hJ : IsCompact (J : Set G))
    {R : Type r} [Group R] [Fintype R] {S : Type s} [Group S] [Fintype S]
    (p : J →* R × S) (χ : R →* (S →* ℂˣ)) (hp : Function.Surjective p)
    (hc : Function.Injective χ) (w : G → ℂ) (hw : IsLocallyConstant w)
    (he : ∀ g : J, w g = (χ (p g).1 (p g).2 : ℂ)) :
    (Fintype.card R : ℂ) * (∫ g in (J : Set G), w g ∂μ) = (μ.real (J : Set G) : ℂ) := by
  choose l hl using hp
  let W (u : R × S) : ℂ := χ u.1 u.2
  have hsum : (∑ u, W u) = (Fintype.card S : ℂ) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem (1 : R) (Finset.mem_univ _)]
    · simp [W]
    · intro i _ hi
      have hne : χ i ≠ 1 := fun h => hi (hc (h.trans (map_one χ).symm))
      exact (Clifford.sum_character_val (χ i)).trans (ite_eq_right hne)
  let f (u : R × S) (g : G) := w ((l u).val * g)
  have hpt (g : G) (hg : g ∈ (J : Set G)) : (∑ u, f u g) = (Fintype.card S : ℂ) := by
    let j : J := ⟨g, hg⟩
    refine Eq.trans ?_ hsum
    apply Fintype.sum_equiv (Equiv.mulRight (p j))
    intro u
    change w ((l u * j : J) : G) = W (u * p j)
    rw [he, map_mul, hl]
  have ht (u : R × S) : (∫ g in (J : Set G), f u g ∂μ) = ∫ g in (J : Set G), w g ∂μ := by
    rw [← integral_indicator J.isOpen.measurableSet, ← integral_indicator J.isOpen.measurableSet,
      ← integral_mul_left_eq_self ((J : Set G).indicator w) (l u).val]
    apply integral_congr_ae
    filter_upwards with g
    have hiff : (l u).val * g ∈ (J : Set G) ↔ g ∈ (J : Set G) :=
      J.toSubgroup.mul_mem_cancel_left (l u).property
    simp only [Set.indicator_apply, hiff, f]
  have hint : ∀ u ∈ (Finset.univ : Finset (R × S)), IntegrableOn (f u) (J : Set G) μ := by
    intro u _
    have hf : Continuous (f u) := hw.continuous.comp (continuous_const.mul continuous_id)
    exact hf.continuousOn.integrableOn_compact hJ
  have htot := setIntegral_congr_fun (μ := μ) J.isOpen.measurableSet hpt
  rw [integral_finsetSum _ hint, setIntegral_const, Complex.real_smul] at htot
  simp only [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    Nat.cast_mul] at htot
  apply mul_right_cancel₀ (show (Fintype.card S : ℂ) ≠ 0 from (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  exact (mul_right_comm _ _ _).trans htot

end SplitPhase

set_option maxHeartbeats 600000 in
theorem splitPhase : SplitPhaseStatement.{g,h,r,s} := by
  intro G _ _ _ _ _ _ H _ _ _ _ _ _ μ _ _ ν _ θ ι V δ τ P J C c a R _ _ S _ _ p χ
    hpush hf hθ hi hj hv hpre hvol hp hc hd hindex hconj hdef d
  let A := twistedTranslation θ a
  let w (g : G) := (μ.real (C.K : Set G) : ℂ) * C.f (A (g * (θ g)⁻¹))
  have hw : IsLocallyConstant w :=
    (C.f.locallyConstant.comp_continuous (A.continuous.comp (continuous_id.mul hθ.inv))).comp
      ((μ.real (C.K : Set G) : ℂ) * ·)
  have hn : (μ.real (C.K : Set G) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos (C.K.isOpen.measure_pos μ ⟨1, C.K.one_mem⟩).ne' C.compact.measure_lt_top.ne).ne'
  have he (g : J) : w g = (χ (p g).1 (p g).2 : ℂ) := by
    obtain ⟨k, hk, hk'⟩ := hdef g
    have htg : A (g.val * (θ g.val)⁻¹) = k.val := by
      change a * (g.val * (θ g.val)⁻¹) * (θ a)⁻¹ = _
      rw [hk, map_mul, mul_inv_rev]
      simp only [mul_assoc]
    unfold w
    rw [htg, C.on_group, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, ← hk', Units.val_inv_eq_inv_val]
  have hpair (g : J) (m : c.K) : ∃ k : C.K,
      A (g.val * ι m * (θ g.val)⁻¹) = k.val ∧ (C.η k : ℂ)⁻¹ = w g * (c.η m : ℂ)⁻¹ := by
    obtain ⟨b, hb, hb'⟩ := hconj g m
    obtain ⟨k, hk, hk'⟩ := hdef g
    refine ⟨b * k, ?_, ?_⟩
    · change a * (g.val * ι m * (θ g.val)⁻¹) * (θ a)⁻¹ = b.val * k.val
      rw [hb, hk, map_mul]
      group
    · rw [map_mul, hb', Units.val_mul, mul_inv_rev, he, ← hk', Units.val_inv_eq_inv_val]
  have hinc (g : G) (hg : g ∈ J) (m : H) (hm : m ∈ c.K) : A (g * ι m * (θ g)⁻¹) ∈ C.K := by
    obtain ⟨k, hk, _⟩ := hpair ⟨g, hg⟩ ⟨m, hm⟩
    exact hk.symm ▸ k.property
  have hph (g : G) (hg : g ∈ J) (m : c.K) (k : C.K)
      (hk : A (g * ι m * (θ g)⁻¹) = k.val) : (C.η k : ℂ)⁻¹ = w g * (c.η m : ℂ)⁻¹ := by
    obtain ⟨l, hl, hl'⟩ := hpair ⟨g, hg⟩ m
    have : k = l := Subtype.ext (hk.symm.trans hl)
    exact this.symm ▸ hl'
  obtain ⟨v, hv', hvp⟩ := (compactFiber μ ν θ ι V δ P J C c a hpush hf hi hj hv hpre hvol hinc).2 w hw hph
  have hcard : d = (Fintype.card R : ℝ) := by
    unfold d
    rw [← hindex, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hd).ne']
  rw [hcard]
  refine ⟨by positivity, v, ?_, hvp⟩
  rw [hv', Complex.ofReal_natCast, mul_left_comm, SplitPhase.average μ J hj p χ hp hc w hw he]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos (J.isOpen.measure_pos μ ⟨1, J.one_mem⟩).ne' hj.measure_lt_top.ne).ne')

end Langlands.Endoscopy.Generic
