import Langlands.Endoscopy.EllipticSL2.ScaledOrbit

/-! # Locally constant germs of elliptic transfer at all torus points -/

noncomputable section

open scoped MatrixGroups Topology NNReal
open Filter MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalClassField

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] {d : F} [Fact (¬ IsSquare d)]
  {w : Torus d} {u : Fˣ} {v : AbsoluteValue F ℝ}

theorem classSign_fixedEntry (hl : LocalClasses d) (hw : w.val.val.im ≠ 0) (i : Fˣ) :
    classSign w (scaled w (i / Units.mk0 w.val.val.im hw)) =
      normWeight d (i : F) * normWeight d w.val.val.im := by
  rw [((hl.2 w hw).2.2.1 _).2, ← normWeight_unit, Units.val_div_eq_div_val,
    Units.val_mk0, normWeight_div hl]

omit [Fact (¬ IsSquare d)] in
theorem sqrt_torusDiscriminant (v : AbsoluteValue F ℝ) (w : Torus d) :
    Real.sqrt (v (torusDiscriminant w)) = Real.sqrt (v (4 * d)) * v w.val.val.im := by
  rw [torusDiscriminant, map_mul, map_pow, Real.sqrt_mul (v.nonneg _),
    Real.sqrt_sq (v.nonneg _)]

variable [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
  (μ : Measure (SL(2, F))) [μ.IsHaarMeasure] {f : SL(2, F) → ℂ}

/-- Orbital integral with representative having fixed upper-right entry `i`,
weighted by the variable part of the absolute discriminant factor. -/
def fixedEntryOrbit (f : SL(2, F) → ℂ) (v : AbsoluteValue F ℝ) (i : Fˣ)
    (hw : w.val.val.im ≠ 0) : ℂ :=
  (v w.val.val.im : ℂ) * groupOrbit μ f (scaled w (i / Units.mk0 w.val.val.im hw))

theorem fixedEntry_difference (hl : LocalClasses d) (hu : u ∉ normSubgroup d)
    (hw : w.val.val.im ≠ 0) :
    fixedEntryOrbit μ f v 1 hw - fixedEntryOrbit μ f v u hw =
      (v w.val.val.im : ℂ) * normWeight d w.val.val.im *
        (groupOrbit μ f (orbitRep w u false) - groupOrbit μ f (orbitRep w u true)) := by
  have he (i : Fˣ) (j : Bool)
      (h : normWeight d (i : F) * normWeight d w.val.val.im = if j then -1 else 1) :
      fixedEntryOrbit μ f v i hw = (v w.val.val.im : ℂ) * groupOrbit μ f (orbitRep w u j) := by
    unfold fixedEntryOrbit
    congr 1
    apply groupOrbit_isConj
    apply ((hl.2 w hw).2.1 ⟨_, ((hl.2 w hw).2.2.1 _).1⟩ ⟨_, orbitRep_trace w u j⟩).mp
    exact (classSign_fixedEntry hl hw i).trans (h.trans (orbitRep_sign hl hw hu j).symm)
  have hn : normWeight d (u : F) = -1 := by
    rw [normWeight_unit, normSign]
    exact ite_eq_right hu
  have hsq := normWeight_sq (d := d) hw
  rcases sq_eq_one_iff.mp hsq with h|h
  · rw [he 1 false (by simp [h]), he u true (by simp only [hn, h]; norm_num), h]
    ring
  · rw [he 1 true (by simp [h]), he u false (by simp only [hn, h]; norm_num), h]
    ring

variable [MeasurableSpace (Torus d)] (dt : Measure (Torus d)) (L : ℂ) (t : Fˣ)

theorem regularTransfer_fixedEntry (hl : LocalClasses d) (hu : u ∉ normSubgroup d)
    (hw : w.val.val.im ≠ 0) :
    regularTransfer μ dt f v L t u w = normWeight d (t : F) * L * (Real.sqrt (v (4 * d)) : ℂ) *
      (fixedEntryOrbit μ f v 1 hw - fixedEntryOrbit μ f v u hw) / (dt.real Set.univ : ℂ) := by
  rw [regularTransfer_expand μ dt L t hl hu hw, fixedEntry_difference μ hl hu hw,
    sqrt_torusDiscriminant, Complex.ofReal_mul]
  ring

variable [ProperSpace F] [CharZero F]

theorem regularTransfer_germ (hv : Continuous v) (hna : IsNonarchimedean v)
    (hmod : ∀ u : Fˣ, ((distribHaarChar F u : ℝ≥0) : ℝ) = v u)
    (hl : LocalClasses d) (hu : u ∉ normSubgroup d) (f : SchwartzBruhat (SL(2, F))) (z : Torus d) :
    ∃ c : ℂ, ∀ᶠ w in 𝓝 z, w.val.val.im ≠ 0 → regularTransferLinear μ dt L t v u f w = c := by
  obtain ⟨g,hg,he⟩ := exists_upper_test μ dt L t hv hna hl hu f
  rw [← he]
  let τ := (embed d z).val.trace
  let P := fun w : Torus d => ∀ δ : SL(2, F), δ.val.trace = (embed d w).val.trace →
    g δ = g (upperChart τ (δ.val 0 0) (δ.val 0 1))
  have ht : Continuous (fun w : Torus d => (embed d w).val.trace) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.comp
      (embed_isEmbedding d).continuous).matrix_trace
  have hp : ∀ᶠ w in 𝓝 z, P w := ht.continuousAt.eventually
    (upperChart_eventually_eq τ g.locallyConstant g.hasCompactSupport hg)
  by_cases hx : ∃ x : Torus d, P x ∧ x.val.val.im ≠ 0
  · obtain ⟨x,px,hx⟩ := hx
    refine ⟨regularTransfer μ dt g v L t u x, ?_⟩
    filter_upwards [hp] with w pw hw
    have hi (i : Fˣ) : fixedEntryOrbit μ g v i hw = fixedEntryOrbit μ g v i hx :=
      scaledOrbit_eq μ hmod g.locallyConstant.continuous g.hasCompactSupport hw hx pw px i
    change regularTransfer μ dt g v L t u w = _
    rw [regularTransfer_fixedEntry μ dt L t hl hu hw, regularTransfer_fixedEntry μ dt L t hl hu hx,
      hi 1, hi u]
  · refine ⟨0, ?_⟩
    filter_upwards [hp] with w pw hw
    exact (hx ⟨w,pw,hw⟩).elim

end Langlands.Endoscopy.EllipticSL2
