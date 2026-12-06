import Langlands.Covering.BorelWeylFactorization
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # The subgroups supported on the final columns of an upper unitriangular matrix -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Langlands.GeneralLinear Langlands.Global HarmonicAnalysis NumberField

universe u

variable {r : ℕ} {R : Type u} [CommRing R]

/-- The strict upper entries in columns of index at least `t`. -/
abbrev tailUpperPattern (t : ℕ) (i j : Fin r) : Prop := i < j ∧ t ≤ j.val

abbrev tailUpperTransitive (t : ℕ) : ∀ ⦃i k j : Fin r⦄,
    tailUpperPattern t i k → tailUpperPattern t k j → tailUpperPattern t i j :=
  fun _ _ _ a b => ⟨a.1.trans b.1, b.2⟩

abbrev TailUpper (R : Type u) [CommRing R] (r t : ℕ) :=
  unitriangularPattern (R := R) (tailUpperPattern (r := r) t) (tailUpperTransitive t)

private theorem tail_entries_zero {t : ℕ} (a : TailUpper R r t) (ij : UpperEntryPair r)
    (h : ij.val.2.val < t) : unitriangularEntryEquiv a.val ij = 0 :=
  a.property ij (fun hp => (not_le_of_gt h) hp.2)

/-- The matrices supported in the final columns form a normal subgroup of the full
upper unitriangular group. -/
instance tailUpper_normal (t : ℕ) : (TailUpper R r t).Normal where
  conj_mem n hn a := by
    let b : TailUpper R r t := ⟨n, hn⟩
    have hb (ij : UpperEntryPair r) (hj : ij.val.2.val < t) :
        unitriangularEntryEquiv (a * n) ij = unitriangularEntryEquiv a ij := by
      rw [unitriangularEntryEquiv_mul, tail_entries_zero b ij hj, add_zero]
      have hs : (∑ k : {k : Fin r // ij.1.1 < k ∧ k < ij.1.2},
          unitriangularEntryEquiv a ⟨(ij.1.1, k), k.2.1⟩ *
            unitriangularEntryEquiv n ⟨(k, ij.1.2), k.2.2⟩) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        rw [tail_entries_zero b ⟨(k, ij.1.2), k.2.2⟩ hj, mul_zero]
      rw [hs, add_zero]
    intro ij hij
    have hj : ij.val.2.val < t := Nat.lt_of_not_ge (fun h => hij ⟨ij.2, h⟩)
    have hs : unitriangularEntryEquiv (a * n * a⁻¹) ij = unitriangularEntryEquiv (a * a⁻¹) ij := by
      simp only [unitriangularEntryEquiv_mul (a * n) a⁻¹, unitriangularEntryEquiv_mul a a⁻¹, hb ij hj]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      have hkt : k.val.val < t := (show k.val.val < ij.val.2.val from k.2.2).trans hj
      rw [hb ⟨(ij.val.1, k), k.2.1⟩ hkt]
    rw [hs, mul_inv_cancel]
    exact Matrix.one_apply_ne ij.2.ne

private theorem mul_entry_sub (a b c d : upperUnipotent r R) (ij : UpperEntryPair r)
    (hac : ∀ kl : UpperEntryPair r, unitriangularEntryGap kl < unitriangularEntryGap ij →
      unitriangularEntryEquiv a kl = unitriangularEntryEquiv c kl)
    (hbd : ∀ kl : UpperEntryPair r, unitriangularEntryGap kl < unitriangularEntryGap ij →
      unitriangularEntryEquiv b kl = unitriangularEntryEquiv d kl) :
    unitriangularEntryEquiv (a * b) ij - unitriangularEntryEquiv (c * d) ij =
      (unitriangularEntryEquiv a ij - unitriangularEntryEquiv c ij) +
        (unitriangularEntryEquiv b ij - unitriangularEntryEquiv d ij) := by
  have hs : (∑ k : {k : Fin r // ij.1.1 < k ∧ k < ij.1.2},
      unitriangularEntryEquiv a ⟨(ij.1.1, k), k.2.1⟩ *
        unitriangularEntryEquiv b ⟨(k, ij.1.2), k.2.2⟩) =
      ∑ k : {k : Fin r // ij.1.1 < k ∧ k < ij.1.2},
        unitriangularEntryEquiv c ⟨(ij.1.1, k), k.2.1⟩ *
          unitriangularEntryEquiv d ⟨(k, ij.1.2), k.2.2⟩ := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hac _ (unitriangularEntryGap_left ij k.2.1 k.2.2),
      hbd _ (unitriangularEntryGap_right ij k.2.1 k.2.2)]
  rw [unitriangularEntryEquiv_mul, unitriangularEntryEquiv_mul, hs]
  abel

private theorem conj_entry_sub (a x y : upperUnipotent r R) (ij : UpperEntryPair r)
    (h : ∀ kl : UpperEntryPair r, unitriangularEntryGap kl < unitriangularEntryGap ij →
      unitriangularEntryEquiv x kl = unitriangularEntryEquiv y kl) :
    unitriangularEntryEquiv (a * x * a⁻¹) ij - unitriangularEntryEquiv (a * y * a⁻¹) ij =
      unitriangularEntryEquiv x ij - unitriangularEntryEquiv y ij := by
  have hxy (kl : UpperEntryPair r) (hkl : unitriangularEntryGap kl < unitriangularEntryGap ij) :
      unitriangularEntryEquiv (a * x) kl = unitriangularEntryEquiv (a * y) kl := by
    apply sub_eq_zero.mp
    rw [mul_entry_sub a x a y kl (fun _ _ => rfl) (fun jl hjl => h jl (hjl.trans hkl)),
      h kl hkl, sub_self, sub_self, add_zero]
  rw [mul_entry_sub _ _ _ _ ij hxy (fun _ _ => rfl), sub_self, add_zero,
    mul_entry_sub _ _ _ _ ij (fun _ _ => rfl) h, sub_self, zero_add]

section Conjugation

variable [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R]

variable (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j)
  [DecidableRel P] [(unitriangularPattern (R := R) P hP).Normal]

omit [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] [DecidableRel P] in
/-- Conjugation of a normal pattern subgroup by an upper unitriangular element is continuous. -/
theorem continuous_unitriangularPattern_conj (a : upperUnipotent r R) :
    Continuous (MulAut.conjNormal (H := unitriangularPattern P hP) a) :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

/-- The conjugation by an upper unitriangular element preserves the entry product of a normal
pattern, for any σ-finite additively invariant scalar measure. -/
theorem measurePreserving_unitriangularPattern_conj (μ : Measure R) [SigmaFinite μ]
    [μ.IsAddLeftInvariant] (a : upperUnipotent r R) :
    let e := unitriangularPatternHomeomorph (R := R) P hP
    MeasurePreserving (fun X => e (MulAut.conjNormal a (e.symm X)))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  let e := unitriangularPatternHomeomorph (R := R) P hP
  let corr (X : UnitriangularPatternEntry P → R) : UnitriangularPatternEntry P → R :=
    e (MulAut.conjNormal a (e.symm X)) - X
  have hc : Continuous corr := (e.continuous.comp
    ((continuous_unitriangularPattern_conj P hP a).comp e.symm.continuous)).sub continuous_id
  have hdep (ij : UnitriangularPatternEntry P) (X Y : UnitriangularPatternEntry P → R)
      (h : ∀ kl : UnitriangularPatternEntry P,
        unitriangularEntryGap kl.val < unitriangularEntryGap ij.val → X kl = Y kl) :
      corr X ij = corr Y ij := by
    let x := (e.symm X).val
    let y := (e.symm Y).val
    have hxy (kl : UpperEntryPair r) (hkl : unitriangularEntryGap kl < unitriangularEntryGap ij.val) :
        unitriangularEntryEquiv x kl = unitriangularEntryEquiv y kl := by
      change unitriangularEntryEquiv ((unitriangularPatternEquiv P hP).symm X).val kl =
        unitriangularEntryEquiv ((unitriangularPatternEquiv P hP).symm Y).val kl
      rw [unitriangularPatternEquiv_symm_entry, unitriangularPatternEquiv_symm_entry]
      by_cases hp : P kl.val.1 kl.val.2
      · simp only [unitriangularPatternExtension, dite_eq_left hp, h ⟨kl, hp⟩ hkl]
      · simp only [unitriangularPatternExtension, dite_eq_right hp]
    have heX : unitriangularEntryEquiv x ij.val = X ij := congrFun (e.apply_symm_apply X) ij
    have heY : unitriangularEntryEquiv y ij.val = Y ij := congrFun (e.apply_symm_apply Y) ij
    have hconj := conj_entry_sub a x y ij.val hxy
    rw [heX, heY] at hconj
    change unitriangularEntryEquiv (a * x * a⁻¹) ij.val - X ij =
      unitriangularEntryEquiv (a * y * a⁻¹) ij.val - Y ij
    rw [← sub_eq_zero] at hconj
    apply sub_eq_zero.mp
    linear_combination hconj
  have hp := finiteTriangularTranslation (UnitriangularPatternEntry P) (fun _ => R)
    (fun _ => μ) (fun ij => unitriangularEntryGap ij.val) corr hc.measurable hdep
  have he : (fun X ij => corr X ij + X ij) = fun X => e (MulAut.conjNormal a (e.symm X)) := by
    funext X ij
    exact sub_add_cancel _ _
  rw [he] at hp
  exact hp

end Conjugation

end Langlands.Covering.GenuineAutomorphic
