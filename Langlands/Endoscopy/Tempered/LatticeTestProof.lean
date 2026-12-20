import Langlands.Endoscopy.Tempered.LatticeTestStatement
import Langlands.Endoscopy.Tempered.GermDilationProof
import Langlands.HarmonicAnalysis.Distribution.Haar
import Langlands.Representation.Clifford.RestrictionHomCount

/-! # Fourier transform and conjugation averaging for a lattice test -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Hecke.TestFunction
open Distribution (conjugationHomeomorph)

universe g y r

private theorem invariant_eq {G : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y]
    {e : OpenPartialHomeomorph Y G} {L : AddSubgroup Y} {f b : SchwartzBruhat G}
    {w : Y → ℂ} (hp : CommonPhase.{g,y,r} e L f w)
    (hb : Function.support b ⊆ e '' (L : Set Y)) (he : ∀ x ∈ L, b (e x) = w x)
    (D : Distribution G) (hD : D.IsConjugationInvariant) : D f = D b := by
  classical
  obtain ⟨hf, R, _, _, a, ha, hχ⟩ := hp
  have hsum : (∑ i, pullback (conjugationHomeomorph (a i)) f) =
      ∑ i, pullback (conjugationHomeomorph (a i)) b := by
    apply Hecke.TestFunction.ext
    intro g
    simp only [Submodule.coe_sum, Finset.sum_apply, pullback_apply,
      Distribution.conjugationHomeomorph_apply]
    by_cases hg : g ∈ e '' (L : Set Y)
    · obtain ⟨x, hx, rfl⟩ := hg
      obtain ⟨χ, heq, h⟩ := hχ x hx
      have hpair (i : R) :
          f (a i * e x * (a i)⁻¹) = (χ i : ℂ) * f (e x) ∧
          b (a i * e x * (a i)⁻¹) = (χ i : ℂ) * w x := by
        obtain ⟨u, hu, hau, hfu, hwu⟩ := h i
        rw [← hau, he u hu]
        exact ⟨hfu, hwu⟩
      simp_rw [fun i => (hpair i).1, fun i => (hpair i).2, ← Finset.sum_mul]
      by_cases htriv : χ = 1
      · rw [heq htriv]
      · rw [Clifford.sum_character_val, ite_eq_right htriv, zero_mul, zero_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h := mt (ha i g) hg
      exact (not_ne_iff.mp fun hn => h (hf hn)).trans (not_ne_iff.mp fun hn => h (hb hn)).symm
  have h := congrArg D hsum
  simp only [map_sum, (Distribution.isConjugationInvariant_iff D).mp hD,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h

theorem latticeTest : LatticeTestStatement.{g,y,r} := by
  intro G _ _ _ _ Y _ _ _ _ _ dY _ B hB e L z f hLo hLc hs hp
  let c : ℂ := dY.real (L : Set Y)
  have hc : c ≠ 0 := by
    have h : 0 < dY.real (L : Set Y) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (hLo.measure_pos dY ⟨0, L.zero_mem⟩).ne' hLc.measure_lt_top.ne
    exact Complex.ofReal_ne_zero.mpr h.ne'
  let u : LocallyConstant Y ℂ :=
    ⟨fun x => B (-z) x, hB.isLocallyConstant.comp_continuous (continuous_const.prodMk continuous_id)⟩
  let φ := c⁻¹ • Distribution.multiplyTest u
    (characteristic ⟨L.isClosed_of_isOpen hLo, hLo⟩ hLc)
  have hφ (x : Y) : φ x =
      c⁻¹ * (B (-z) x * (L : Set Y).indicator (fun _ => (1 : ℂ)) x) := by
    simp only [φ, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      Distribution.multiplyTest_apply]
    rfl
  have hL : Function.support φ ⊆ (L : Set Y) := by
    intro x hx
    by_contra h
    exact hx (by rw [hφ, Set.indicator_of_notMem h, mul_zero, mul_zero])
  obtain ⟨b, _, hb, he⟩ := GermDilation.transport e φ (hL.trans hs)
  have hbL : Function.support b ⊆ e '' (L : Set Y) := by
    intro g hg
    have ht := hb hg
    refine ⟨e.symm g, hL ?_, e.right_inv ht⟩
    rw [Function.mem_support, ← he _ (e.map_target ht), e.right_inv ht]
    exact hg
  refine ⟨φ, b, hL, hbL, he, ?_, invariant_eq hp hbL ?_⟩
  · intro x
    change (∫ y, B x y * φ y ∂dY) = _
    calc
      _ = c⁻¹ * bicharacterFourier dY B ((L : Set Y).indicator fun _ => (1 : ℂ)) (x - z) := by
        rw [bicharacterFourier, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        rw [hφ, sub_eq_add_neg, hB.map_add_left]
        ring
      _ = _ := by
        rw [BicharacterFourier.Internal.bicharacterFourier_indicator dY hB L hLo]
        by_cases hx : x ∈ dualCell hB L z
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem
            (show x - z ∈ (hB.annihilator L : Set Y) from hx)]
          exact inv_mul_cancel₀ hc
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem
            (show x - z ∉ (hB.annihilator L : Set Y) from hx), mul_zero]
  · intro x hx
    rw [he _ (hs hx), hφ, Set.indicator_of_mem hx, mul_one]

end Langlands.Endoscopy.Tempered
