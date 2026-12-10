import Mathlib.RingTheory.MvPowerSeries.Equiv

/-! # Specializing coefficients to formal arcs -/

noncomputable section

namespace Langlands.Algebra.HarishChandra.PowerSeriesSpecialization

open PowerSeries

variable {A B : Type*} [CommRing A] [CommRing B]

private theorem hasSubst_X : MvPowerSeries.HasSubst
    (fun _ : Option Unit => (X : PowerSeries B)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => PowerSeries.constantCoeff_X

private def diagonal : PowerSeries (PowerSeries B) →+* PowerSeries B :=
  (MvPowerSeries.substAlgHom hasSubst_X).toRingHom.comp
    (MvPowerSeries.optionEquivLeft Unit B).symm.toRingHom

private theorem optionEquivLeft_rename_some (p : PowerSeries B) :
    MvPowerSeries.optionEquivLeft Unit B
        (MvPowerSeries.rename (Option.some : Unit → Option Unit) p) = C p := by
  apply PowerSeries.ext
  intro n
  apply MvPowerSeries.ext
  intro d
  rw [MvPowerSeries.coeff_coeff_optionEquivLeft, coeff_C]
  cases n with
  | zero =>
      have he : d.optionElim 0 = d.embDomain (Function.Embedding.some : Unit ↪ Option Unit) := by
        ext i
        cases i <;> simp [Finsupp.embDomain_some_some]
      rw [he]
      exact MvPowerSeries.coeff_embDomain_rename Function.Embedding.some p d
  | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n), map_zero]
      apply MvPowerSeries.coeff_rename_eq_zero
      rintro ⟨e, he⟩
      have hh := congrArg (fun x : Option Unit →₀ ℕ => x none) he
      change (Finsupp.mapDomain (Function.Embedding.some : Unit ↪ Option Unit) e) none = _ at hh
      rw [← Finsupp.embDomain_eq_mapDomain Function.Embedding.some] at hh
      simpa using hh.symm

private theorem diagonal_apply (p : PowerSeries (PowerSeries B)) :
    diagonal p = MvPowerSeries.subst (fun _ : Option Unit => (X : PowerSeries B))
      ((MvPowerSeries.optionEquivLeft Unit B).symm p) :=
  MvPowerSeries.substAlgHom_apply hasSubst_X _

@[simp] private theorem diagonal_C (p : PowerSeries B) : diagonal (C p) = p := by
  have he := optionEquivLeft_rename_some p
  rw [diagonal_apply, ← he, AlgEquiv.symm_apply_apply, MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp Option.some) hasSubst_X]
  have hvars : (fun i : Unit =>
      MvPowerSeries.subst (fun _ : Option Unit => (X : PowerSeries B))
        (MvPowerSeries.X (R := B) (Option.some i))) = (MvPowerSeries.X : Unit → PowerSeries B) := by
    funext i
    cases i
    exact MvPowerSeries.subst_X hasSubst_X _
  change MvPowerSeries.subst (fun i : Unit =>
    MvPowerSeries.subst (fun _ : Option Unit => (X : PowerSeries B))
      (MvPowerSeries.X (R := B) (Option.some i))) p = p
  rw [hvars, MvPowerSeries.subst_self]
  rfl

@[simp] private theorem diagonal_X : diagonal (X : PowerSeries (PowerSeries B)) = X := by
  have hx : (MvPowerSeries.optionEquivLeft Unit B).symm X = MvPowerSeries.X none := by
    apply (MvPowerSeries.optionEquivLeft Unit B).injective
    simp
  rw [diagonal_apply, hx]
  exact MvPowerSeries.subst_X hasSubst_X _

private theorem constantCoeff_diagonal (p : PowerSeries (PowerSeries B)) :
    constantCoeff (diagonal p) = constantCoeff (constantCoeff p) := by
  let e := MvPowerSeries.optionEquivLeft Unit B
  let r := MvPowerSeries.constantCoeff (e.symm p)
  have hzero : MvPowerSeries.constantCoeff (e.symm p - MvPowerSeries.C r) = 0 := by
    simp [r]
  have he := MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_X (B := B))
    (fun _ => PowerSeries.constantCoeff_X (R := B)) hzero
  rw [MvPowerSeries.subst_sub hasSubst_X, map_sub, MvPowerSeries.subst_C,
    MvPowerSeries.constantCoeff_C, sub_eq_zero] at he
  rw [diagonal_apply]
  refine he.trans ?_
  change r = MvPowerSeries.constantCoeff (constantCoeff p)
  simpa only [r, e, coeff_zero_eq_constantCoeff_apply, Finsupp.optionElim_zero, Finsupp.single_zero,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply, AlgEquiv.apply_symm_apply] using
    (MvPowerSeries.coeff_coeff_optionEquivLeft (e.symm p) 0 0).symm

/-- Extend a map from the coefficient ring to formal arcs to a map of power
series rings sending the outer formal variable to the arc parameter. -/
def specialize (f : A →+* PowerSeries B) : PowerSeries A →+* PowerSeries B :=
  diagonal.comp (PowerSeries.map f)

@[simp] theorem specialize_C (f : A →+* PowerSeries B) (a : A) :
    specialize f (C a) = f a := by
  simp [specialize]

@[simp] theorem specialize_X (f : A →+* PowerSeries B) :
    specialize f X = X := by
  simp [specialize]

@[simp] theorem constantCoeff_specialize (f : A →+* PowerSeries B) (p : PowerSeries A) :
    constantCoeff (specialize f p) = constantCoeff (f (constantCoeff p)) := by
  rw [specialize, RingHom.comp_apply, constantCoeff_diagonal,
    ← coeff_zero_eq_constantCoeff_apply (PowerSeries.map f p), coeff_map,
    coeff_zero_eq_constantCoeff_apply]

end Langlands.Algebra.HarishChandra.PowerSeriesSpecialization
