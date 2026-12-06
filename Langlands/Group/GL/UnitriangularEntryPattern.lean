import Langlands.Group.GL.UnitriangularEntryCoordinates

/-! # Subgroups of upper unitriangular matrices with prescribed allowed entries -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GeneralLinear

open MeasureTheory HarmonicAnalysis

universe u

variable {r : ℕ} {R : Type u} [CommRing R]

/-- The allowed strictly upper entry positions of a pattern. -/
abbrev UnitriangularPatternEntry (P : Fin r → Fin r → Prop) :=
  {ij : UpperEntryPair r // P ij.val.1 ij.val.2}

/-- The upper unitriangular subgroup supported on a transitive pattern of entries. -/
def unitriangularPattern (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) :
    Subgroup (upperUnipotent r R) where
  carrier := {g | ∀ ij : UpperEntryPair r, ¬ P ij.val.1 ij.val.2 → unitriangularEntryEquiv g ij = 0}
  one_mem' := fun ij _ => Matrix.one_apply_ne ij.2.ne
  mul_mem' {g h} hg hh := by
    intro ij hij
    rw [unitriangularEntryEquiv_mul, hg ij hij, hh ij hij, zero_add, zero_add]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : P ij.val.1 k.val
    · rw [hh ⟨(k, ij.val.2), k.2.2⟩ (fun hkj => hij (hP hik hkj)), mul_zero]
    · rw [hg ⟨(ij.val.1, k), k.2.1⟩ hik, zero_mul]
  inv_mem' {g} hg := by
    have H (m : ℕ) : ∀ ij : UpperEntryPair r, unitriangularEntryGap ij < m →
        ¬ P ij.val.1 ij.val.2 → unitriangularEntryEquiv (g⁻¹) ij = 0 := by
      induction m with
      | zero => intro ij hj; omega
      | succ m ih =>
        intro ij hm hij
        have hs : (∑ k : {k : Fin r // ij.1.1 < k ∧ k < ij.1.2},
            unitriangularEntryEquiv g ⟨(ij.1.1, k), k.2.1⟩ *
              unitriangularEntryEquiv (g⁻¹) ⟨(k, ij.1.2), k.2.2⟩) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          by_cases hik : P ij.val.1 k.val
          · have hgk := unitriangularEntryGap_right ij k.2.1 k.2.2
            rw [ih ⟨(k, ij.val.2), k.2.2⟩ (by omega) (fun hkj => hij (hP hik hkj)), mul_zero]
          · rw [hg ⟨(ij.val.1, k), k.2.1⟩ hik, zero_mul]
        simpa only [mul_inv_cancel, unitriangularEntryEquiv_apply (g := (1 : upperUnipotent r R)),
          Subgroup.coe_one, Units.val_one, Matrix.one_apply_ne ij.2.ne,
          hg ij hij, hs, zero_add, add_zero, eq_comm] using unitriangularEntryEquiv_mul g g⁻¹ ij
    exact fun ij => H (unitriangularEntryGap ij + 1) ij (Nat.lt_succ_self _)

variable (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j)

/-- Extend an allowed-entry array by zero at forbidden positions. -/
def unitriangularPatternExtension [DecidableRel P]
    (X : UnitriangularPatternEntry P → R) (ij : UpperEntryPair r) : R :=
  if h : P ij.val.1 ij.val.2 then X ⟨ij, h⟩ else 0

/-- Read the allowed strictly upper entries of a matrix in a pattern subgroup. -/
def unitriangularPatternEquiv [DecidableRel P] :
    unitriangularPattern (R := R) P hP ≃ (UnitriangularPatternEntry P → R) where
  toFun g ij := unitriangularEntryEquiv g.val ij.val
  invFun X := ⟨unitriangularEntryEquiv.symm (unitriangularPatternExtension P X), fun ij h => by
    rw [unitriangularEntryEquiv.apply_symm_apply, unitriangularPatternExtension, dite_eq_right h]⟩
  left_inv g := by
    apply Subtype.ext
    apply unitriangularEntryEquiv.injective
    rw [unitriangularEntryEquiv.apply_symm_apply]
    funext ij
    by_cases hij : P ij.val.1 ij.val.2
    · simp [unitriangularPatternExtension, hij]
    · exact (dite_eq_right hij).trans (g.property ij hij).symm
  right_inv X := by
    funext ij
    change unitriangularEntryEquiv
      (unitriangularEntryEquiv.symm (unitriangularPatternExtension P X)) ij.val = X ij
    rw [unitriangularEntryEquiv.apply_symm_apply, unitriangularPatternExtension, dite_eq_left ij.property]

@[simp] theorem unitriangularPatternEquiv_apply [DecidableRel P]
    (g : unitriangularPattern (R := R) P hP) (ij : UnitriangularPatternEntry P) :
    unitriangularPatternEquiv P hP g ij = unitriangularEntryEquiv g.val ij.val := rfl

@[simp] theorem unitriangularPatternEquiv_symm_entry [DecidableRel P]
    (X : UnitriangularPatternEntry P → R) (ij : UpperEntryPair r) :
    unitriangularEntryEquiv ((unitriangularPatternEquiv P hP).symm X).val ij =
      unitriangularPatternExtension P X ij :=
  congrFun (unitriangularEntryEquiv.apply_symm_apply _) ij

variable [TopologicalSpace R]

theorem continuous_unitriangularPatternExtension [DecidableRel P] :
    Continuous (unitriangularPatternExtension P (R := R)) := by
  refine continuous_pi fun ij => ?_
  simp only [unitriangularPatternExtension]
  split_ifs with h
  · exact continuous_apply (⟨ij, h⟩ : UnitriangularPatternEntry P)
  · exact continuous_const

/-- A pattern subgroup is homeomorphic to the array of its allowed entries. -/
def unitriangularPatternHomeomorph [IsTopologicalRing R] [DecidableRel P] :
    unitriangularPattern (R := R) P hP ≃ₜ (UnitriangularPatternEntry P → R) where
  toEquiv := unitriangularPatternEquiv P hP
  continuous_toFun := continuous_pi fun ij =>
    (continuous_apply ij.val).comp
      ((unitriangularEntryHomeomorph (R := R)).continuous.comp continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk
    ((unitriangularEntryHomeomorph (R := R)).symm.continuous.comp
      (continuous_unitriangularPatternExtension P)) _

section Measure

variable [IsTopologicalRing R] [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
  [DecidableRel P]

omit [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R] in
private theorem unitriangularPatternExtension_congr {X Y : UnitriangularPatternEntry P → R}
    (ij : UpperEntryPair r) (h : ∀ h : P ij.val.1 ij.val.2, X ⟨ij, h⟩ = Y ⟨ij, h⟩) :
    unitriangularPatternExtension P X ij = unitriangularPatternExtension P Y ij := by
  by_cases hp : P ij.val.1 ij.val.2
  · simp [unitriangularPatternExtension, hp, h hp]
  · simp [unitriangularPatternExtension, hp]

/-- In pattern coordinates, every left translation preserves the entry product measure
of an additive invariant scalar measure. -/
theorem measurePreserving_unitriangularPattern_left (μ : Measure R) [SigmaFinite μ]
    [μ.IsAddLeftInvariant] (a : unitriangularPattern (R := R) P hP) :
    let e := unitriangularPatternHomeomorph (R := R) P hP
    MeasurePreserving (fun X => e (a * e.symm X)) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  let e := unitriangularPatternHomeomorph (R := R) P hP
  let corr (X : UnitriangularPatternEntry P → R) : UnitriangularPatternEntry P → R :=
    e (a * e.symm X) - X
  have hc : Continuous corr :=
    (e.continuous.comp (continuous_const.mul e.symm.continuous)).sub continuous_id
  have hdep (ij : UnitriangularPatternEntry P) (X Y : UnitriangularPatternEntry P → R)
      (h : ∀ kl : UnitriangularPatternEntry P,
        unitriangularEntryGap kl.val < unitriangularEntryGap ij.val → X kl = Y kl) :
      corr X ij = corr Y ij := by
    change unitriangularEntryEquiv (a.val * (e.symm X).val) ij.val - X ij =
      unitriangularEntryEquiv (a.val * (e.symm Y).val) ij.val - Y ij
    simp only [unitriangularEntryEquiv_mul,
      show ∀ Z : UnitriangularPatternEntry P → R, (e.symm Z) =
        (unitriangularPatternEquiv P hP).symm Z from fun _ => rfl,
      unitriangularPatternEquiv_symm_entry]
    rw [show unitriangularPatternExtension P X ij.val = X ij by
      simp [unitriangularPatternExtension, ij.property],
      show unitriangularPatternExtension P Y ij.val = Y ij by
        simp [unitriangularPatternExtension, ij.property]]
    have hs : ∀ (k : {k : Fin r // ij.1.1.1 < k ∧ k < ij.1.1.2}),
        unitriangularPatternExtension P X ⟨(k, ij.1.1.2), k.2.2⟩ =
          unitriangularPatternExtension P Y ⟨(k, ij.1.1.2), k.2.2⟩ :=
      fun k => unitriangularPatternExtension_congr P _ (fun hk =>
        h ⟨_, hk⟩ (unitriangularEntryGap_right ij.val k.2.1 k.2.2))
    simp only [hs]
    abel
  have hp := finiteTriangularTranslation (UnitriangularPatternEntry P) (fun _ => R)
    (fun _ => μ) (fun ij => unitriangularEntryGap ij.val) corr hc.measurable hdep
  have he : (fun X ij => corr X ij + X ij) = fun X => e (a * e.symm X) := by
    funext X ij
    exact sub_add_cancel _ _
  rw [he] at hp
  exact hp

/-- In pattern coordinates, every right translation preserves the entry product measure
of an additive invariant scalar measure. -/
theorem measurePreserving_unitriangularPattern_right (μ : Measure R) [SigmaFinite μ]
    [μ.IsAddLeftInvariant] (a : unitriangularPattern (R := R) P hP) :
    let e := unitriangularPatternHomeomorph (R := R) P hP
    MeasurePreserving (fun X => e (e.symm X * a)) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  let e := unitriangularPatternHomeomorph (R := R) P hP
  let corr (X : UnitriangularPatternEntry P → R) : UnitriangularPatternEntry P → R :=
    e (e.symm X * a) - X
  have hc : Continuous corr :=
    (e.continuous.comp (e.symm.continuous.mul continuous_const)).sub continuous_id
  have hdep (ij : UnitriangularPatternEntry P) (X Y : UnitriangularPatternEntry P → R)
      (h : ∀ kl : UnitriangularPatternEntry P,
        unitriangularEntryGap kl.val < unitriangularEntryGap ij.val → X kl = Y kl) :
      corr X ij = corr Y ij := by
    change unitriangularEntryEquiv ((e.symm X).val * a.val) ij.val - X ij =
      unitriangularEntryEquiv ((e.symm Y).val * a.val) ij.val - Y ij
    simp only [unitriangularEntryEquiv_mul,
      show ∀ Z : UnitriangularPatternEntry P → R, (e.symm Z) =
        (unitriangularPatternEquiv P hP).symm Z from fun _ => rfl,
      unitriangularPatternEquiv_symm_entry]
    rw [show unitriangularPatternExtension P X ij.val = X ij by
      simp [unitriangularPatternExtension, ij.property],
      show unitriangularPatternExtension P Y ij.val = Y ij by
        simp [unitriangularPatternExtension, ij.property]]
    have hs : ∀ (k : {k : Fin r // ij.1.1.1 < k ∧ k < ij.1.1.2}),
        unitriangularPatternExtension P X ⟨(ij.1.1.1, k), k.2.1⟩ =
          unitriangularPatternExtension P Y ⟨(ij.1.1.1, k), k.2.1⟩ :=
      fun k => unitriangularPatternExtension_congr P _ (fun hk =>
        h ⟨_, hk⟩ (unitriangularEntryGap_left ij.val k.2.1 k.2.2))
    simp only [hs]
    abel
  have hp := finiteTriangularTranslation (UnitriangularPatternEntry P) (fun _ => R)
    (fun _ => μ) (fun ij => unitriangularEntryGap ij.val) corr hc.measurable hdep
  have he : (fun X ij => corr X ij + X ij) = fun X => e (e.symm X * a) := by
    funext X ij
    exact sub_add_cancel _ _
  rw [he] at hp
  exact hp

end Measure

end Langlands.GeneralLinear
