import Langlands.Global.GeneralLinearResidualDatumSignedPoles

/-! # Propagating sign identities from imaginary parameters -/
noncomputable section
open NumberField Set Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.Global.GeneralLinearResidual
variable {α : Type*} {b : ℕ} {L : Fin b → α} {s : Fin b → ℂ}
local notation "Z" => (Fin b → ℂ)

/-- A holomorphic test on a path from zero to one is determined by
values along a short straight line in any nonzero direction at zero. -/
private theorem along_interval {U : Set Z} (ho : IsOpen U) {f : Z → ℂ}
    (hf : DifferentiableOn ℂ f U) {l : ℂ → Z} (hl : Differentiable ℂ l)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, l t ∈ U) {c : ℂ} (hc : c ≠ 0)
    (hz : ∀ᶠ t : ℝ in 𝓝 0, f (l (t * c)) = 0) : f (l 1) = 0 := by
  let S := Complex.ofReal '' Icc (0 : ℝ) 1
  have ha : AnalyticOnNhd ℂ (f ∘ l) S := by
    apply ((hf.comp hl.differentiableOn (show MapsTo l (l ⁻¹' U) U from fun _ h => h)).analyticOnNhd
      (ho.preimage hl.continuous)).mono
    rintro _ ⟨t,ht,rfl⟩
    exact hm t ht
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * c) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Continuous (fun t : ℝ => (t : ℂ) * c) := by fun_prop
      simpa only [Complex.ofReal_zero, zero_mul] using
        (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht') hc
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), (f ∘ l) z = 0 :=
    ht.frequently (hz.filter_mono nhdsWithin_le_nhds).frequently
  have h0 : (0 : ℂ) ∈ S := ⟨0,left_mem_Icc.mpr zero_le_one,Complex.ofReal_zero⟩
  have h1 : (1 : ℂ) ∈ S := ⟨1,right_mem_Icc.mpr zero_le_one,Complex.ofReal_one⟩
  exact ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn) h0 hfreq h1

private def realPartLine (z : Z) (w : ℂ) (i : Fin b) : ℂ :=
  (z i).re * w + (z i).im * Complex.I

private theorem line_neighbourhood {U : Set Z} (ho : IsOpen U)
    (hU : ∀ z : Z, Antitone (fun i => (z i).re) → z ∈ U)
    (hs : Antitone (fun i => (s i).re)) :
    ∃ V : Set Z, IsOpen V ∧ s ∈ V ∧ ∀ z ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, realPartLine z t ∈ U := by
  let e := fun p : Z × ℝ => realPartLine p.1 p.2
  have he : Continuous e := by unfold e realPartLine; fun_prop
  have hsub : {s} ×ˢ Icc (0 : ℝ) 1 ⊆ e ⁻¹' U := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    change z = s at hz
    subst z
    apply hU
    intro i j hij
    simpa [e, realPartLine] using mul_le_mul_of_nonneg_right (hs hij) ht.1
  obtain ⟨V,W,hV,_,hv,hw,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (ho.preimage he) hsub
  exact ⟨V,hV,hv rfl,fun z hz t ht => @h (z,t) ⟨hz,hw ht⟩⟩

/-- Vanishing on the imaginary slice near zero propagates on the equality
hyperplane, up to an open neighbourhood of an ordered point. -/
private theorem zero_on_equality {U : Set Z} (ho : IsOpen U)
    (hU : ∀ z : Z, Antitone (fun i => (z i).re) → z ∈ U)
    {f : Z → ℂ} (hf : DifferentiableOn ℂ f U) {i j : Fin b}
    (he : ∀ᶠ z in 𝓝 (0 : Z), (∀ k, (z k).re = 0) → z i = z j → f z = 0)
    {z : Z} (hl : ∀ t ∈ Icc (0 : ℝ) 1, realPartLine z t ∈ U) (hz : z i = z j) : f z = 0 := by
  have him (y : Z) (hy : ∀ k, (y k).re = 0) (hij : y i = y j) : f y = 0 := by
    have hd : Differentiable ℂ (fun w : ℂ => w • y) := by fun_prop
    have hr (t : ℝ) (k) : (((t : ℂ) • y) k).re = 0 := by simp [hy]
    have hm (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) • y ∈ U := by
      apply hU
      intro a b _
      simp only [hr]
      exact le_rfl
    have ht : Tendsto (fun t : ℝ => (t : ℂ) • y) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero, zero_smul] using
        (hd.continuous.comp Complex.continuous_ofReal).continuousAt (x := 0) |>.tendsto
    have hall : ∀ᶠ t : ℝ in 𝓝 0, f (((t : ℂ) * 1) • y) = 0 := by
      filter_upwards [ht.eventually he] with t h
      rw [mul_one]
      exact h (hr t) (by simp only [Pi.smul_apply, hij])
    simpa using along_interval ho hf hd hm one_ne_zero hall
  have hd : Differentiable ℂ (realPartLine z) := by unfold realPartLine; fun_prop
  have h1 : realPartLine z 1 = z := by funext k; simp [realPartLine, Complex.re_add_im]
  rw [← h1]
  apply along_interval ho hf hd hl Complex.I_ne_zero
  exact Eventually.of_forall fun t => him _ (by intro k; simp [realPartLine])
    (by simp only [realPartLine,hz])

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)

/-- Sign identities for imaginary parameters near zero at equal labelled positions. -/
def HasUnitarySigns (g : Fin C.l → Z → ℂ) (L : Fin b → α) : Prop :=
  ∀ p ∈ dominantPairs L, ∀ w ∈ C.weylSlots hc, ∀ᶠ z in 𝓝 (0 : Z),
    (∀ i, (z i).re = 0) → z p.1 = z p.2 →
      g (C.indexOfSlot hc (w * Equiv.swap p.1 p.2)) z = -g (C.indexOfSlot hc w) z

variable {C hc} {g : Fin C.l → (Fin b → ℂ) → ℂ}

theorem HasUnitarySigns.equalitySigns (h : C.HasUnitarySigns hc g L)
    (H : C.HasDominantBounds g L) (hs : Antitone (fun i => (s i).re)) :
    C.HasEqualitySigns hc g L s := by
  obtain ⟨U,G,ho,hU,hG,_⟩ := H
  obtain ⟨V,hV,hv,hl⟩ := line_neighbourhood ho hU hs
  refine ⟨V,hV,hv,?_⟩
  intro p hp z hz he hn w hw
  let a := C.indexOfSlot hc (w * Equiv.swap p.1 p.2)
  let c := C.indexOfSlot hc w
  have hP : p ∈ dominantPairs L := (Finset.mem_filter.mp hp).1
  have hzero : G a z + G c z = 0 := by
    refine zero_on_equality ho hU ((hG a).1.add (hG c).1) ?_ (hl z hz) he
    filter_upwards [h p hP w hw] with y hy
    intro hr heq
    have hyU : y ∈ U := hU _ (fun i j _ => by simp [hr])
    have hne : coordinateDifferenceProduct (dominantPairs L) 1 y ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun q _ => sub_ne_zero.mpr fun hq => ?_
      simpa [hr] using congrArg Complex.re hq
    change G a y + G c y = 0
    rw [(hG a).2 y hyU hne, (hG c).2 y hyU hne, show g a y = -g c y from hy hr heq,
      mul_neg, neg_add_cancel]
  have hzU : z ∈ U := by
    have h1 : realPartLine z 1 = z := by funext i; simp [realPartLine, Complex.re_add_im]
    simpa only [Complex.ofReal_one, h1] using hl z hz 1 (right_mem_Icc.mpr zero_le_one)
  rw [(hG a).2 z hzU hn, (hG c).2 z hzU hn, ← mul_add] at hzero
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hzero).resolve_left hn)

end DatumGramContour

open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation DatumGramContour
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}

theorem HasDatumPacketEvaluation.speh_of_unitary_signs (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 1 < b) (hr : Antitone (fun i => (s i).re))
    (h : ∀ (hb' : 0 < b) (C : DatumGramContour F a d hd) (hc : C.HasCorootChart),
      ∃ g R, C.IsInversionContinuation hc hb' φ (sourceLabels S) g R ∧
        C.HasUnitarySigns hc g (sourceLabels S)) :
    HasResidualSpehShape F d (datumNormTwists F S s) := by
  apply H.speh_of_ordered_signs hb hr
  intro hb' C hc
  obtain ⟨g,R,hg,hs⟩ := h hb' C hc
  exact ⟨g,R,hg,hs.equalitySigns (hasDominantBounds_iff.mpr ⟨_, hg.1.complete⟩) hr⟩

end Langlands.Global.GeneralLinearResidual
