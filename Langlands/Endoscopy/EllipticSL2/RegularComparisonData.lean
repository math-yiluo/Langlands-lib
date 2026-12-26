import Langlands.Endoscopy.EllipticSL2.CharacterOrbits

/-! # Comparing possibly discontinuous functions on the regular set -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable
attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] {d : F} [Fact (¬ IsSquare d)]
  (φ : genuineSpace d) (A : ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom)
  (g : Torus d → ℂ)

/-- On the regular locus the section and every twisted auxiliary function give
one ordinary function. No restriction is made on the singular fibres. -/
def RegularComparisonData : Prop :=
  ∀ (z : Torus d), z.val.val.im ≠ 0 →
    φ.val (rootSection d z) = g z ∧
    ∀ (ρ : (Extension d)ˣ →ₜ* ℂˣ) (y : (Extension d)ˣ), hilbertMap d y = z →
      (A ρ).val y = g z * (ρ y : ℂ)

variable [CharZero F] {φ A g}

theorem RegularComparisonData.unique {k : Torus d → ℂ} (h : RegularComparisonData φ A g)
    (h' : RegularComparisonData φ A k) (hg : Continuous g) (hk : Continuous k) : g = k :=
  eq_of_eqOn_regular hg hk fun z hz => (h z hz).1.symm.trans (h' z hz).1

variable (hl : LocalClasses d)

/-- Genuineness extends the equation on the section to each regular fibre. -/
theorem RegularComparisonData.root (h : RegularComparisonData φ A g)
    (z : Torus d) (hz : z.val.val.im ≠ 0) (p : rootCover d) (hp : rootProjection d p = z) :
    φ.val p = (genuineEquiv hl g).val p := by
  rw [genuine_eval hl φ.property p, genuineEquiv_apply, hp, (h z hz).1]

omit [CharZero F] in
theorem RegularComparisonData.auxiliary (h : RegularComparisonData φ A g)
    (z : Torus d) (hz : z.val.val.im ≠ 0) (ρ : (Extension d)ˣ →ₜ* ℂˣ)
    (y : (Extension d)ˣ) (hy : hilbertMap d y = z) :
    (A ρ).val y = (auxiliaryLift ρ.toMonoidHom g).val y := by
  rw [auxiliaryLift_apply, hy]
  exact (h z hz).2 ρ y hy

variable [ProperSpace F]

theorem regularComparisonData_iff_of_continuous (hφ : Continuous φ.val)
    (hA : ∀ ρ, Continuous (A ρ).val) (hg : Continuous g) :
    RegularComparisonData φ A g ↔
      φ = genuineEquiv hl g ∧ ∀ ρ, A ρ = auxiliaryLift ρ.toMonoidHom g := by
  constructor
  · intro h
    constructor
    · obtain ⟨k, rfl⟩ := (genuineEquiv hl).surjective φ
      apply congrArg (genuineEquiv hl)
      refine eq_of_eqOn_regular ((genuineEquiv_continuous_iff hl k).mp hφ) hg ?_
      intro z hz
      simpa [genuineEquiv_apply] using (h z hz).1
    · intro ρ
      obtain ⟨k, hk⟩ := (auxiliaryLift_bijective ρ.toMonoidHom).2 (A ρ)
      rw [← hk]
      apply congrArg (auxiliaryLift ρ.toMonoidHom)
      have hc := hA ρ
      rw [← hk] at hc
      refine eq_of_eqOn_regular ((auxiliaryLift_continuous_iff (ρ := ρ.toMonoidHom)
        ρ.continuous k).mp hc) hg ?_
      intro z hz
      obtain ⟨y,hy⟩ := hilbertMap_surjective z
      have he := (h z hz).2 ρ y hy
      rw [← hk, auxiliaryLift_apply, hy] at he
      exact mul_right_cancel₀ (ρ y).ne_zero he
  · rintro ⟨rfl,he⟩ z _
    constructor
    · simp [genuineEquiv_apply]
    · intro ρ y hy
      rw [he ρ, auxiliaryLift_apply, hy]
      rfl

section Orbits

variable {u : Fˣ} (f : SL(2, F) → ℂ) (v : AbsoluteValue F ℝ) (L : ℂ) (t : Fˣ)
  (m : RegularMeasures d u)

include hl in
theorem transfersComparisonFamily_iff_regularComparisonData
    (hL : L ^ 2 = normWeight d (-1)) (ht : Transfers f v L t m g)
    (hχ : ∃ χ : (Extension d)ˣ →ₜ* ℂˣ, IsChi d χ.toMonoidHom) :
    TransfersComparisonFamily f v L t m φ A ↔ RegularComparisonData φ A g := by
  have hr := (transfersRoot_iff f v L t hl m hL g).mpr ht
  have ha (ρ χ : (Extension d)ˣ →ₜ* ℂˣ) (s : Fˣ) (hc : IsChi d χ.toMonoidHom) :
      TransfersAuxiliary f v L t ρ.toMonoidHom χ.toMonoidHom
        (continuousInverseRestriction χ).toMonoidHom s m (auxiliaryLift ρ.toMonoidHom g) := by
    rw [← auxiliaryComparison_lift hl]
    exact (transfersAuxiliary_iff _ _ _ _ _ _ _ _ _ _ hc
      ((continuousComparison_iff hc _).mpr rfl) _).mpr hr
  constructor
  · rintro ⟨hroot,haux⟩ z hz
    constructor
    · have he := (hroot z hz _ (rootProjection_section z)).trans
        (hr z hz _ (rootProjection_section z)).symm
      simpa [genuineEquiv_apply] using he
    · intro ρ y hy
      obtain ⟨χ,hc⟩ := hχ
      have he := (haux ρ χ 1 hc z hz y hy).trans (ha ρ χ 1 hc z hz y hy).symm
      rw [auxiliaryLift_apply, hy] at he
      exact he
  · intro h
    exact ⟨fun z hz p hp => (h.root hl z hz p hp).trans (hr z hz p hp),
      fun ρ χ s hc z hz y hy => (h.auxiliary z hz ρ y hy).trans (ha ρ χ s hc z hz y hy)⟩

variable [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
  (μ : Measure (SL(2, F))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) [dt.IsHaarMeasure]

include hl in
theorem transfersComparisonFamily_all_iff (hL : L ^ 2 = normWeight d (-1))
    (ht : ∀ (u : Fˣ), u ∉ normSubgroup d → ∀ m : RegularMeasures d u,
      (∀ z hz, CompatibleOrbits μ dt (m z hz)) → Transfers f v L t m g)
    (hχ : ∃ χ : (Extension d)ˣ →ₜ* ℂˣ, IsChi d χ.toMonoidHom) :
    (∀ (u : Fˣ), u ∉ normSubgroup d → ∀ m : RegularMeasures d u,
      (∀ z hz, CompatibleOrbits μ dt (m z hz)) →
        TransfersComparisonFamily f v L t m φ A) ↔ RegularComparisonData φ A g := by
  have he (w : Fˣ) (hw : w ∉ normSubgroup d) (ν : RegularMeasures d w)
      (h : ∀ z hz, CompatibleOrbits μ dt (ν z hz)) :=
    transfersComparisonFamily_iff_regularComparisonData (φ := φ) (A := A)
      hl f v L t ν hL (ht w hw ν h) hχ
  constructor
  · intro h
    obtain ⟨w,hw⟩ := exists_nonNorm hl
    obtain ⟨ν,hν⟩ := exists_regularMeasures w μ dt
    exact (he w hw ν hν).mp (h w hw ν hν)
  · exact fun h w hw ν hν => (he w hw ν hν).mpr h

end Orbits

end Langlands.Endoscopy.EllipticSL2
