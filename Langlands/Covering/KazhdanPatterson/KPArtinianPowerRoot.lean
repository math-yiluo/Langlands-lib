import Mathlib.Dynamics.Newton
import Langlands.Covering.KazhdanPatterson.KPPolynomialPowerRoot
import Langlands.Covering.KazhdanPatterson.KPRegularPowerDescent

/-! # Power roots in the characteristic polynomial algebra -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands _root_.Polynomial _root_.Algebra
open scoped Classical

variable {F A : Type*} [Field F] [CommRing A] {r n : ℕ} [NeZero n]

/-- Lift simultaneous residue field roots through the nilradical using the
invertible derivative of the power polynomial at a unit. -/
theorem exists_pow_of_maximal [IsArtinianRing A] (hn : IsUnit (n : A)) {a : A} (ha : IsUnit a)
    (h : ∀ m : MaximalSpectrum A, ∃ b : A ⧸ m.asIdeal, b ^ n = Ideal.Quotient.mk m.asIdeal a) :
    ∃ b : A, b ^ n = a := by
  choose y hy using h
  let e := IsArtinianRing.quotNilradicalEquivPi A
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e.symm y)
  have hnil : IsNilpotent (x ^ n - a) := by
    rw [← mem_nilradical, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_pow, hx]
    apply e.injective
    rw [map_pow, e.apply_symm_apply]
    exact funext hy
  have hu : IsUnit x := by
    apply (isUnit_pow_iff (NeZero.ne n)).mp
    simpa only [sub_add_cancel] using hnil.isUnit_add_right_of_commute ha (Commute.all _ _)
  let P : A[X] := X ^ n - C a
  have hval : IsNilpotent (aeval x P) := by simpa [P] using hnil
  have hd : IsUnit (aeval x (derivative P)) := by
    simpa [P, derivative_X_pow] using hn.mul (hu.pow (n - 1))
  obtain ⟨b, _, hb⟩ := (existsUnique_nilpotent_sub_and_aeval_eq_zero hval hd).exists
  exact ⟨b, by simpa [P, sub_eq_zero] using hb⟩

/-- The tautological class in the characteristic polynomial algebra of an
invertible matrix is a unit, also when the algebra has nilpotents. -/
theorem isUnit_charpolyRoot (g : GeneralLinear r F) : IsUnit (AdjoinRoot.root g.val.charpoly) := by
  let p := g.val.charpoly
  have hc : p.coeff 0 ≠ 0 := by
    intro he
    have hd : g.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det g).ne_zero
    rw [Matrix.det_eq_sign_charpoly_coeff, show g.val.charpoly.coeff 0 = 0 from he, mul_zero] at hd
    exact hd rfl
  have hd : X ∣ C (p.coeff 0) - p := X_dvd_iff.mpr (by simp)
  have hm := map_dvd (AdjoinRoot.mk p) hd
  rw [map_sub, AdjoinRoot.mk_self, sub_zero] at hm
  exact isUnit_of_dvd_unit hm (((isUnit_iff_ne_zero.mpr hc).map C).map (AdjoinRoot.mk p))

/-- A power root in the characteristic polynomial algebra, prior to evaluating
at the matrix. -/
def kpCharpolyPower (n : ℕ) (g : GeneralLinear r F) : Prop :=
  ∃ b : AdjoinRoot g.val.charpoly, b ^ n = AdjoinRoot.root g.val.charpoly

theorem kpCharpolyPower_iff [CharZero F] (g : GeneralLinear r F) :
    kpCharpolyPower n g ↔ ∀ m : MaximalSpectrum (AdjoinRoot g.val.charpoly),
      ∃ b : (AdjoinRoot g.val.charpoly) ⧸ m.asIdeal,
        b ^ n = Ideal.Quotient.mk m.asIdeal (AdjoinRoot.root g.val.charpoly) := by
  constructor
  · rintro ⟨b, hb⟩ m
    exact ⟨Ideal.Quotient.mk m.asIdeal b, by rw [← map_pow, hb]⟩
  let R := AdjoinRoot g.val.charpoly
  let : Module.Finite F R := g.val.charpoly_monic.finite_adjoinRoot
  let : IsArtinianRing R := .of_finite F R
  have hn : IsUnit (n : R) := by
    simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : F) ≠ 0)).map
      (algebraMap F R)
  exact exists_pow_of_maximal hn (isUnit_charpolyRoot g)

/-- The polynomial root commutes with the full centralizer of the power. -/
theorem kpCharpolyPower.exists_root {g : GeneralLinear r F} (h : kpCharpolyPower n g) :
    ∃ x : GeneralLinear r F, x ^ n = g ∧ x.val ∈ F[g.val] ∧
      ∀ y : GeneralLinear r F, Commute y g → Commute y x := by
  obtain ⟨b, hb⟩ := h
  let a := charpolyRootEvaluation g.val b
  have ha : a ^ n = g.val := by
    unfold a
    rw [← map_pow, hb, charpolyRootEvaluation_root]
  have hu : IsUnit a := (isUnit_pow_iff (NeZero.ne n)).mp (ha.symm ▸ g.isUnit)
  have hm : a ∈ F[g.val] := by
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective b
    rw [adjoin_singleton_eq_range_aeval]
    exact ⟨p, by unfold a; rw [← hp, charpolyRootEvaluation_mk]; rfl⟩
  refine ⟨hu.unit, Units.ext ?_, hm, ?_⟩
  · rw [Units.val_pow_eq_pow_val]
    exact ha
  intro y hy
  exact Units.ext (commute_of_mem_adjoin_singleton_of_commute hm
    (show Commute y.val g.val from congrArg Units.val hy.eq)).eq

end Langlands.KazhdanPatterson
