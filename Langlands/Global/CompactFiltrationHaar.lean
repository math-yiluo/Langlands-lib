import Langlands.Global.CompactFiltrationContraction
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Group.Pointwise

/-! # Haar measure and strictly contracting perturbations -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalAddGroup G]

/-- A continuous error term on an additive subgroup with values in the first
filtration term and a gain of one step for differences. -/
structure IsFiltrationPerturbation (J : ℕ → AddSubgroup G) (I : AddSubgroup G)
    (f : G → G) : Prop where
  le : J 0 ≤ I
  continuous : Continuous f
  range : MapsTo f I (J 0)
  gain : ∀ n, ∀ x ∈ I, ∀ y ∈ I, x - y ∈ J n → f x - f y ∈ J (n+1)

namespace IsFiltrationPerturbation

variable {J : ℕ → AddSubgroup G} {I : AddSubgroup G} {f : G → G}
    (p : IsFiltrationPerturbation J I f) (h : IsSeparatedCompactFiltration J)
include p h

theorem bijOn : BijOn (fun x => x + f x) I I :=
  h.bijOn_add p.le f p.continuous p.range p.gain

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [μ.IsAddHaarMeasure] (hc : IsCompact (I : Set G))
include hc

omit p h in
private theorem average {K : AddSubgroup G} (hl : K ≤ I)
    (ν : Measure K) [IsProbabilityMeasure ν] (g : G → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in I, ∫⁻ z : K, g (x + z.val) ∂ν ∂μ) = ∫⁻ x in I, g x ∂μ := by
  have : IsFiniteMeasure (μ.restrict I) := ⟨by rw [restrict_apply_univ]; exact hc.measure_lt_top⟩
  have hm : Measurable (fun t : G × K => g (t.1 + t.2.val)) :=
    hg.comp (measurable_fst.add (measurable_subtype_coe.comp measurable_snd))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have he (z : K) : (∫⁻ x in I, g (x + z.val) ∂μ) = ∫⁻ x in I, g x ∂μ := by
    have hpre : (· + z.val) ⁻¹' (I : Set G) = I := by
      ext x
      exact I.add_mem_cancel_right (hl z.property)
    rw [← lintegral_map hg (measurable_add_const z.val), ← hpre, ← restrict_map
      (measurable_add_const z.val) hc.measurableSet, map_add_right_eq_self, hpre]
  simp_rw [he]
  simp

private theorem invariant_lintegral (n : ℕ) (g : G → ℝ≥0∞) (hg : Measurable g)
    (hinv : ∀ x, ∀ z ∈ J n, g (x+z) = g x) :
    (∫⁻ x in I, g (x + f x) ∂μ) = ∫⁻ x in I, g x ∂μ := by
  induction n generalizing g with
  | zero =>
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    exact hinv x _ (p.range hx)
  | succ n ih =>
    let K := J n
    have hl : K ≤ I := (antitone_nat_of_succ_le h.step (Nat.zero_le n)).trans p.le
    let : CompactSpace K := isCompact_iff_compactSpace.mp (h.compact n)
    let ν : Measure K := addHaarMeasure ⊤
    let : IsProbabilityMeasure ν := ⟨addHaarMeasure_self⟩
    let k := fun x : G => ∫⁻ z : K, g (x + z.val) ∂ν
    have hk : Measurable k := by
      have hm : Measurable (fun t : G × K => g (t.1 + t.2.val)) :=
        hg.comp (measurable_fst.add (measurable_subtype_coe.comp measurable_snd))
      exact hm.lintegral_prod_right'
    have hki : ∀ x, ∀ z ∈ J n, k (x+z) = k x := by
      intro x z hz
      simp only [k,add_assoc]
      exact lintegral_add_left_eq_self (μ := ν) (fun w : K => g (x+w.val)) ⟨z,hz⟩
    have he : Measurable (fun x => g (x + f x)) := hg.comp (measurable_id.add p.continuous.measurable)
    refine (average μ hc hl ν _ he).symm.trans (Eq.trans ?_ ((ih k hk hki).trans
      (average μ hc hl ν g hg)))
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    apply lintegral_congr
    intro z
    have hd := p.gain n (x+z.val) (I.add_mem hx (hl z.property)) x hx
      (by simpa only [add_sub_cancel_left] using z.property)
    convert hinv (x + f x + z.val) _ hd using 2
    abel

omit p hc [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem inter_thicken (s : Set G) (hs : IsClosed s) :
    (⋂ n, s + (J n : Set G)) = s := by
  ext x
  constructor
  · intro hx
    let A := fun n => (J n : Set G) ∩ (fun z => x - z) ⁻¹' s
    have ha (n) : IsClosed (A n) := (h.compact n).isClosed.inter
      (hs.preimage (continuous_const.sub continuous_id))
    have hn (n) : (A n).Nonempty := by
      obtain ⟨y,hy,z,hz,he⟩ := mem_iInter.mp hx n
      exact ⟨z,hz,show x - z ∈ s by rwa [← he,add_sub_cancel_right]⟩
    obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
      (fun n _ hy => ⟨h.step n hy.1,hy.2⟩) hn
      ((h.compact 0).of_isClosed_subset (ha 0) inter_subset_left) ha
    have h0 := h.separated z (fun n => (mem_iInter.mp hz n).1)
    have he : x - z ∈ s := (mem_iInter.mp hz 0).2
    rwa [h0,sub_zero] at he
  · intro hx
    exact mem_iInter.mpr fun n => ⟨x,hx,0,(J n).zero_mem,add_zero x⟩

/-- The perturbation of the identity preserves additive Haar measure on the
compact subgroup, even when the filtration terms are not open. -/
theorem measurePreserving : MeasurePreserving (fun x => x + f x) (μ.restrict I) (μ.restrict I) := by
  let T := fun x => x + f x
  have hm : Measurable T := measurable_id.add p.continuous.measurable
  have : IsFiniteMeasure (μ.restrict I) := ⟨by rw [restrict_apply_univ]; exact hc.measure_lt_top⟩
  refine ⟨hm,?_⟩
  change (μ.restrict I).map T = _
  apply ext_of_generate_finite _ ?_ isPiSystem_isClosed
  · intro s hs
    let A := fun n => s + (J n : Set G)
    have ha (n) : MeasurableSet (A n) := (hs.add_right_of_isCompact (h.compact n)).measurableSet
    have hd : Antitone A := antitone_nat_of_succ_le fun n => add_subset_add_left (h.step n)
    have hlim (ρ : Measure G) [IsFiniteMeasure ρ] : ρ s = ⨅ n, ρ (A n) :=
      (congrArg ρ (inter_thicken h s hs).symm).trans
        (hd.measure_iInter (fun n => (ha n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩)
    rw [hlim,hlim (μ.restrict I)]
    apply iInf_congr
    intro n
    rw [← lintegral_indicator_one (ha n), ← lintegral_indicator_one (ha n),
      lintegral_map (measurable_one.indicator (ha n)) hm]
    apply p.invariant_lintegral h μ hc n _ (measurable_one.indicator (ha n))
    intro x z hz
    have he : x + z ∈ A n ↔ x ∈ A n := by
      constructor
      · rintro ⟨y,hy,w,hw,he⟩
        change y + w = x + z at he
        exact ⟨y,hy,w-z,(J n).sub_mem hw hz,show y + (w-z) = x by
          rw [← add_sub_assoc,he,add_sub_cancel_right]⟩
      · rintro ⟨y,hy,w,hw,rfl⟩
        exact ⟨y,hy,w+z,(J n).add_mem hw hz,(add_assoc _ _ _).symm⟩
    by_cases hx : x ∈ A n
    · rw [indicator_of_mem (he.mpr hx),indicator_of_mem hx]; rfl
    · rw [indicator_of_notMem (mt he.mp hx),indicator_of_notMem hx]
  · rw [map_apply hm MeasurableSet.univ,preimage_univ]
  · rw [BorelSpace.measurable_eq (α := G),borel_eq_generateFrom_isClosed]

end IsFiltrationPerturbation
end Langlands.Global.WeilSiegel
