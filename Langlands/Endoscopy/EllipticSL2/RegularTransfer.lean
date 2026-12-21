import Langlands.Endoscopy.EllipticSL2.GroupIntegral

/-! # Regular elliptic transfer and change of representatives -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

section Algebra

variable {F : Type} [Field F] {d : F} [Fact (¬ IsSquare d)] {z z' : Torus d} {u u' : Fˣ}

theorem reindex_orbitRep (hl : LocalClasses d) (hz : z.val.val.im ≠ 0)
    (hz' : z'.val.val.im ≠ 0) (hu : u ∉ normSubgroup d) (hu' : u' ∉ normSubgroup d)
    (ht : (embed d z).val.trace = (embed d z').val.trace) :
    ∃ e : Equiv.Perm Bool, ∀ i, IsConj (orbitRep z u i) (orbitRep z' u' (e i)) := by
  have hex (i : Bool) : ∃ j, IsConj (orbitRep z u i) (orbitRep z' u' j) := by
    let c : matrixClasses z' := Quotient.mk _ ⟨orbitRep z u i, (orbitRep_trace z u i).trans ht⟩
    obtain ⟨j, hj⟩ := (orbitClass_bijective hl hz' hu').2 c
    exact ⟨j, Quotient.exact hj.symm⟩
  choose p hp using hex
  have hinj : Function.Injective p := by
    intro i j hij
    apply (orbitClass_bijective hl hz hu).1
    have h := hp i
    rw [hij] at h
    exact Quotient.sound (h.trans (hp j).symm)
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj), hp⟩

theorem factor_isConj (v : AbsoluteValue F ℝ) (L : ℂ) (hl : LocalClasses d) {δ δ' : SL(2, F)}
    (hδ : Matches z δ) (hδ' : Matches z δ') (he : IsConj δ δ') :
    factor v L z δ = factor v L z δ' := by
  have hs : classSign z δ = classSign z δ' :=
    ((hl.2 z hδ.1).2.1 ⟨δ, hδ.2⟩ ⟨δ', hδ'.2⟩).mpr he
  rw [factor, factor, ite_eq_left hδ, ite_eq_left hδ', hs]

end Algebra

variable {F : Type} [NormedField F] {d : F} [Fact (¬ IsSquare d)] {u u' : Fˣ}
  [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] [MeasurableSpace (Torus d)]
  (μ : Measure (SL(2, F))) (dt : Measure (Torus d)) (f : SL(2, F) → ℂ)
  (v : AbsoluteValue F ℝ) (L : ℂ) (t : Fˣ)

open Classical in
/-- The regular formula, set to zero at singular elements as a convention. -/
def regularTransfer (u : Fˣ) (z : Torus d) : ℂ :=
  if z.val.val.im ≠ 0 then
    normWeight d (t : F) * ∑ i, factor v L z (orbitRep z u i) *
      (groupOrbit μ f (orbitRep z u i) / (dt.real Set.univ : ℂ))
  else 0

theorem regularTransfer_congr [μ.IsHaarMeasure] (hl : LocalClasses d)
    (hu : u ∉ normSubgroup d) (hu' : u' ∉ normSubgroup d) {z z' : Torus d}
    (h : z' = z ∨ z' = z⁻¹) :
    regularTransfer μ dt f v L t u z = regularTransfer μ dt f v L t u' z' := by
  have ht : (embed d z).val.trace = (embed d z').val.trace := by
    rcases h with rfl | rfl
    · rfl
    · rw [trace_embed, trace_embed, torus_inv_val]
      simp
  have he : z.val.val.im ≠ 0 ↔ z'.val.val.im ≠ 0 := by
    rcases h with rfl | rfl
    · rfl
    · rw [torus_inv_val]
      simp
  unfold regularTransfer
  by_cases hz : z.val.val.im ≠ 0
  · have hz' := he.mp hz
    rw [ite_eq_left hz, ite_eq_left hz']
    obtain ⟨e, hp⟩ := reindex_orbitRep hl hz hz' hu hu' ht
    congr 1
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [groupOrbit_isConj μ f (hp i)]
    have hδ : Matches z (orbitRep z u i) := ⟨hz, orbitRep_trace _ _ _⟩
    have hδ' : Matches z (orbitRep z' u' (e i)) :=
      ⟨hz, (orbitRep_trace _ _ _).trans ht.symm⟩
    rw [factor_isConj v L hl hδ hδ' (hp i)]
    rcases h with rfl | rfl
    · rfl
    · rw [factor_inv v L hl]
  · rw [ite_eq_right hz, ite_eq_right (mt he.mpr hz)]

theorem regularTransfer_inv [μ.IsHaarMeasure] (hl : LocalClasses d) (hu : u ∉ normSubgroup d)
    (z : Torus d) : regularTransfer μ dt f v L t u z⁻¹ = regularTransfer μ dt f v L t u z :=
  (regularTransfer_congr μ dt f v L t hl hu hu (Or.inr rfl)).symm

variable [ProperSpace F] {μ dt f}

theorem transfers_regularTransfer {m : RegularMeasures d u}
    (h : ∀ z hz, CompatibleOrbits μ dt (m z hz)) (hf : Continuous f) (hc : HasCompactSupport f) :
    Transfers f v L t m (regularTransfer μ dt f v L t u) := by
  intro z hz
  rw [regularTransfer, ite_eq_left hz, orbitSum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h z hz).orbitValue_eq hz hf hc]

theorem transfers_iff_regularTransfer (hl : LocalClasses d) (hu : u ∉ normSubgroup d)
    (hu' : u' ∉ normSubgroup d) {m : RegularMeasures d u}
    (h : ∀ z hz, CompatibleOrbits μ dt (m z hz)) (hf : Continuous f) (hc : HasCompactSupport f)
    (g : Torus d → ℂ) :
    Transfers f v L t m g ↔ ∀ z : Torus d, z.val.val.im ≠ 0 →
      g z = regularTransfer μ dt f v L t u' z := by
  have he (z : Torus d) (hz : z.val.val.im ≠ 0) := by
    have := (h z hz).1
    exact (regularTransfer_congr μ dt f v L t hl hu' hu (Or.inl (rfl : z = z))).trans
      (transfers_regularTransfer v L t h hf hc z hz)
  exact ⟨fun hg z hz => (hg z hz).trans (he z hz).symm,
    fun hg z hz => (hg z hz).trans (he z hz)⟩

end Langlands.Endoscopy.EllipticSL2
