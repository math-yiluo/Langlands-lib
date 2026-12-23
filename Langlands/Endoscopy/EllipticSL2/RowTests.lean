import Langlands.Endoscopy.EllipticSL2.TraceTests
import Langlands.Endoscopy.EllipticSL2.TransferGerm

/-! # Compact open sets with a uniform elliptic orbital difference -/

noncomputable section

open scoped MatrixGroups Topology NNReal
open Filter MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalClassField

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology
attribute [local instance] torus_compact sl2_locallyCompact

variable {F : Type} [NontriviallyNormedField F] {d : F} {W V U : Set F}

/-- Cut out a rectangle in the trace and first row coordinates. -/
def rowBox (W V U : Set F) : Set (SL(2, F)) :=
  {δ | δ.val.trace ∈ W ∧ δ.val 0 0 ∈ V ∧ δ.val 0 1 ∈ U}

theorem rowBox_clopen (hw : IsClopen W) (hv : IsClopen V) (hu : IsClopen U) :
    IsClopen (rowBox W V U) := by
  have hc : Continuous (fun δ : SL(2, F) => δ.val) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous
  exact (hw.preimage hc.matrix_trace).inter
    ((hv.preimage (hc.matrix_elem 0 0)).inter (hu.preimage (hc.matrix_elem 0 1)))

theorem rowBox_compact (hw : IsCompact W) (hv : IsCompact V) (hu : IsCompact U)
    (h0 : (0 : F) ∉ U) : IsCompact (rowBox W V U) := by
  let e := fun p : F × F × F => upperChart p.1 p.2.1 p.2.2
  have hc : ContinuousOn e (W ×ˢ V ×ˢ U) := fun p hp =>
    (upperChart_continuousAt (τ := p.1) (p := p.2) (fun h => h0 (h ▸ hp.2.2))).continuousWithinAt
  have he : rowBox W V U = e '' (W ×ˢ V ×ˢ U) := by
    ext δ
    constructor
    · exact fun h => ⟨(_,_,_),h,upperChart_eq δ (fun h' => h0 (h' ▸ h.2.2))⟩
    · rintro ⟨⟨τ,A,y⟩,⟨ht,ha,hy⟩,rfl⟩
      have hn : y ≠ 0 := fun h => h0 (h ▸ hy)
      simp only [e, rowBox, Set.mem_ofPred_eq, upperChart_val _ _ _ hn, Matrix.trace_fin_two]
      simpa using And.intro ht (And.intro ha hy)
  rw [he]
  exact (hw.prod (hv.prod hu)).image_of_continuousOn hc

theorem rowBox_chart {τ : F} (ht : τ ∈ W) (h0 : (0 : F) ∉ U) (δ : SL(2, F))
    (hw : δ.val.trace ∈ W) :
    δ ∈ rowBox W V U ↔ upperChart τ (δ.val 0 0) (δ.val 0 1) ∈ rowBox W V U := by
  by_cases h : δ.val 0 1 = 0
  · simp [rowBox, h, upperChart, h0]
  · rw [Matrix.trace_fin_two] at hw
    simp [rowBox, upperChart_val _ _ _ h, Matrix.trace_fin_two, ht, hw]

/-- Indicator of a compact open set in the group. -/
def boxTest {B : Set (SL(2, F))} (hc : IsCompact B) (ho : IsClopen B) :
    SchwartzBruhat (SL(2, F)) :=
  ⟨B.indicator (fun _ => 1), (LocallyConstant.charFn ℂ ho).isLocallyConstant,
    HasCompactSupport.intro hc fun _ hx => Set.indicator_of_notMem hx _⟩

theorem trace_conjugate (δ x : SL(2, F)) : (x⁻¹ * δ * x).val.trace = δ.val.trace := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mul]

variable [ProperSpace F] [CharZero F] [Fact (¬ IsSquare d)] {z : Torus d}
  [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] (μ : Measure (SL(2, F))) [μ.IsHaarMeasure]
  {v : AbsoluteValue F ℝ} {u : Fˣ}

omit [CharZero F] in
theorem boxTest_orbit_ne_zero {B : Set (SL(2, F))} (hc : IsCompact B) (ho : IsClopen B)
    (hz : z.val.val.im ≠ 0) (i : Fˣ) (hi : scaled z i ∈ B) :
    groupOrbit μ (boxTest hc ho) (scaled z i) ≠ 0 := by
  let p := fun x : SL(2, F) => x⁻¹ * scaled z i * x
  have hp : IsProperMap p := scaled_proper hz i
  have he : groupOrbit μ (boxTest hc ho) (scaled z i) = μ.real (p ⁻¹' B) • (1 : ℂ) := by
    change (∫ x, (p ⁻¹' B).indicator (fun _ => (1 : ℂ)) x ∂μ) = _
    exact integral_indicator_const _ (ho.isOpen.preimage hp.continuous).measurableSet
  have hn : 0 < μ (p ⁻¹' B) := (ho.isOpen.preimage hp.continuous).measure_pos μ
    ⟨1, by simpa [p] using hi⟩
  rw [he]
  exact smul_ne_zero (ENNReal.toReal_pos hn.ne' (hp.isCompact_preimage hc).measure_lt_top.ne).ne'
    one_ne_zero

omit [ProperSpace F] [CharZero F] [BorelSpace (SL(2, F))] [μ.IsHaarMeasure] in
theorem fixedEntryOrbit_zero (hl : LocalClasses d) (hu : u ∉ normSubgroup d)
    (v : AbsoluteValue F ℝ) (hz : z.val.val.im ≠ 0) {f : SL(2, F) → ℂ}
    (hs : ∀ δ, f δ ≠ 0 → normWeight d (δ.val 0 1) = 1) : fixedEntryOrbit μ f v u hz = 0 := by
  let i := u / Units.mk0 z.val.val.im hz
  have h (x : SL(2, F)) : f (x⁻¹ * scaled z i * x) = 0 := by
    by_contra hx
    have ht := ((hl.2 z hz).2.2.1 i).1
    have htx := (trace_conjugate (scaled z i) x).trans ht
    have hsign := ((hl.2 z hz).2.1 ⟨_,htx⟩ ⟨_,ht⟩).mpr (isConj_iff.mpr ⟨x,by group⟩)
    change classSign z (x⁻¹ * scaled z i * x) = classSign z (scaled z (u / Units.mk0 _ hz)) at hsign
    rw [classSign_fixedEntry hl hz, classSign_eq, normWeight_div hl, hs _ hx] at hsign
    have hn := mul_right_cancel₀ (show normWeight d z.val.val.im ≠ 0 by
      intro he
      simpa [he] using normWeight_sq (d := d) hz) hsign
    have hu' : normWeight d (u : F) = -1 := by
      rw [normWeight_unit, normSign]
      exact ite_eq_right hu
    rw [hu'] at hn
    norm_num at hn
  change _ * (∫ x, f (x⁻¹ * scaled z i * x) ∂μ) = _
  simp [h]

theorem exists_uniform_difference [TotallyDisconnectedSpace F]
    (hl : LocalClasses d) (hu : u ∉ normSubgroup d)
    (hmod : ∀ a : Fˣ, ((distribHaarChar F a : ℝ≥0) : ℝ) = v a) :
    ∃ (f : SchwartzBruhat (SL(2, F))) (c : ℂ), c ≠ 0 ∧
      ∀ (w : Torus d) (hw : w.val.val.im ≠ 0),
        fixedEntryOrbit μ f v 1 hw - fixedEntryOrbit μ f v u hw = c := by
  classical
  let z := cayley d 1
  have hz : z.val.val.im ≠ 0 := by
    rw [show z = cayley d 1 from rfl, cayley_im]
    exact div_ne_zero (mul_ne_zero two_ne_zero one_ne_zero) (cayley_den_ne_zero d 1)
  obtain ⟨φ,hφ⟩ := exists_trace_test (fun _ : Torus d => (1 : ℂ))
    (IsLocallyConstant.const 1) (fun _ => rfl)
  let W := {x | φ x = 1}
  have hw : IsClopen W := φ.locallyConstant.isClopen_fiber 1
  have hwc : IsCompact W := φ.hasCompactSupport.of_isClosed_subset hw.isClosed
    (fun x hx => subset_tsupport _ (show φ x ≠ 0 by rw [show φ x = 1 from hx]; exact one_ne_zero))
  obtain ⟨V,hvc,hv,hzv,_⟩ := exists_compact_clopen (show Set.univ ∈ 𝓝 z.val.val.re from univ_mem)
  have hN : ∀ᶠ x in 𝓝 (1 : F), normWeight d x = 1 := by
    simpa using normWeight_eventually_eq hl (one_ne_zero : (1 : F) ≠ 0)
  obtain ⟨U,huc,ho,h1,hsub⟩ := exists_compact_clopen hN
  have h0 : (0 : F) ∉ U := fun h => by
    have : normWeight d 0 = 1 := hsub h
    simp at this
  let B := rowBox W V U
  let f := boxTest (rowBox_compact hwc hvc huc h0) (rowBox_clopen hw hv ho)
  have hs : ∀ δ, f δ ≠ 0 → normWeight d (δ.val 0 1) = 1 := by
    intro δ hδ
    have h : δ ∈ B := by
      by_contra he
      exact hδ (Set.indicator_of_notMem he (fun _ => (1 : ℂ)))
    exact hsub h.2.2
  have ht (w : Torus d) (δ : SL(2, F)) (he : δ.val.trace = (embed d w).val.trace) :
      f δ = f (upperChart (torusTrace z) (δ.val 0 0) (δ.val 0 1)) := by
    have h : δ.val.trace ∈ W := he.symm ▸ (show (embed d w).val.trace ∈ W from hφ w)
    have hiff := rowBox_chart (V := V) (show torusTrace z ∈ W from hφ z) h0 δ h
    simp only [f, boxTest, Set.indicator, ← hiff]
  refine ⟨f, fixedEntryOrbit μ f v 1 hz, ?_, fun w hw' => ?_⟩
  · refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (v.pos hz).ne')
      (boxTest_orbit_ne_zero μ _ _ hz _ ?_)
    refine ⟨?_,hzv,?_⟩
    · rw [((hl.2 z hz).2.2.1 _).1]
      exact hφ z
    · change (↑((1 : Fˣ) / Units.mk0 _ hz) : F) * z.val.val.im ∈ U
      rw [Units.val_div_eq_div_val, Units.val_mk0, div_mul_cancel₀ _ hz, Units.val_one]
      exact h1
  · rw [fixedEntryOrbit_zero μ hl hu v hw' hs, sub_zero]
    exact scaledOrbit_eq μ hmod f.continuous f.hasCompactSupport hw' hz (ht w) (ht z) 1

end Langlands.Endoscopy.EllipticSL2
