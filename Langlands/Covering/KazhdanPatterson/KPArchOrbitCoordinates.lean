import Langlands.Covering.KazhdanPatterson.KPArchAbelTransform
import Langlands.Covering.KazhdanPatterson.KPComplexTorusJacobian

/-! # Triangular change of variables on a complex diagonal orbit -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.GeneralLinear Langlands.GeneralLinear.Iwasawa
open ComplexExceptional (conjDiag conjDiag_val upperEntryCoordinates_conjDiag entryScale)
open MeasureTheory
open scoped Matrix.Norms.Operator

variable {k : ℕ}
local notation "G" => Langlands.GeneralLinear k ℂ
local notation "N" => Langlands.GeneralLinear.upperUnipotent k ℂ
local notation "P" => UpperEntryPair k
local notation "Z" => UpperEntryPair k → ℂ
local notation "D" => Fin k → ℂˣ
local notation "e" => upperEntryCoordinates k («K» := ℂ)

/-- Linear coefficient of the orbit map in one upper entry. -/
def orbitCoefficient (a : D) (p : P) : ℂ := 1 - (entryScale a p : ℂ)

theorem orbitCoefficient_ne_zero {a : D} (ha : Function.Injective a) (p : P) :
    orbitCoefficient a p ≠ 0 := by
  intro h
  have he : entryScale a p = 1 := Units.ext (sub_eq_zero.mp h).symm
  exact p.property.ne (ha (inv_mul_eq_one.mp he))

/-- Entries of `d⁻¹ u⁻¹ d u`, with `u` given by its upper entries. -/
def orbitCoordinates (a : D) (z : Z) : Z :=
  e ((conjDiag a ((e).symm z))⁻¹ * (e).symm z)

theorem continuous_orbitCoordinates (a : D) : Continuous (orbitCoordinates a) := by
  have hd : Continuous (conjDiag a) := by
    apply continuous_induced_rng.mpr
    change Continuous fun u : N => (conjDiag a u).val
    simp only [conjDiag_val]
    fun_prop
  exact (e).continuous.comp ((hd.comp (e).symm.continuous).inv.mul (e).symm.continuous)

theorem diagonal_mul_orbitCoordinates (a : D) (z : Z) :
    diagonalUnits a * ((e).symm (orbitCoordinates a z) : G) =
      ((e).symm z : G)⁻¹ * diagonalUnits a * ((e).symm z : G) := by
  rw [orbitCoordinates, Homeomorph.symm_apply_apply, Subgroup.coe_mul,
    Subgroup.coe_inv, conjDiag_val]
  group

private def gap (p : P) : ℕ := p.1.2.val - p.1.1.val

private theorem orbitCoordinates_eq (a : D) (z : Z) (p : P) :
    orbitCoordinates a z p = orbitCoefficient a p * z p -
      ∑ l : {l : Fin k // p.1.1 < l ∧ l < p.1.2},
        (entryScale a ⟨(p.1.1,l),l.2.1⟩ : ℂ) * z ⟨(p.1.1,l),l.2.1⟩ *
          orbitCoordinates a z ⟨(l,p.1.2),l.2.2⟩ := by
  let v := conjDiag a ((e).symm z)
  have h := upperEntryCoordinates_mul v (v⁻¹ * (e).symm z) p
  rw [mul_inv_cancel_left, Homeomorph.apply_symm_apply] at h
  simp only [v, upperEntryCoordinates_conjDiag, Homeomorph.apply_symm_apply] at h
  unfold orbitCoordinates orbitCoefficient
  linear_combination -h

private theorem orbitCoordinates_depends (a : D) (x y : Z) (p : P)
    (h : ∀ q : P, gap q < gap p → x q = y q) :
    orbitCoordinates a x p - orbitCoefficient a p * x p =
      orbitCoordinates a y p - orbitCoefficient a p * y p := by
  induction p using (measure gap).wf.induction with
  | h p ih =>
    rw [orbitCoordinates_eq, orbitCoordinates_eq a y, sub_right_comm, sub_self,
      sub_right_comm (orbitCoefficient a p * y p), sub_self]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    have hi : p.1.1.val < l.val.val := l.2.1
    have hj : l.val.val < p.1.2.val := l.2.2
    have h₁ : gap (k := k) ⟨(p.1.1,l),l.2.1⟩ < gap p := by simp only [gap]; omega
    have h₂ : gap (k := k) ⟨(l,p.1.2),l.2.2⟩ < gap p := by simp only [gap]; omega
    have hh := ih ⟨(l,p.1.2),l.2.2⟩ h₂ (fun q hq => h q (lt_trans hq h₂))
    rw [h _ h₂] at hh
    rw [h _ h₁, sub_left_inj.mp hh]

/-- Removing the diagonal linear part leaves a product-measure preserving shear. -/
theorem orbitCoordinates_shear {a : D} (ha : Function.Injective a) :
    MeasurePreserving (fun z : Z => fun p => orbitCoordinates a z p / orbitCoefficient a p)
      volume volume := by
  let f := fun (z : Z) (p : P) =>
    (orbitCoordinates a z p - orbitCoefficient a p * z p) / orbitCoefficient a p
  have hc : Continuous f := by
    apply continuous_pi
    intro p
    exact (((continuous_apply p).comp (continuous_orbitCoordinates a)).sub
      (continuous_const.mul (continuous_apply p))).div_const _
  have hp := Langlands.HarmonicAnalysis.finiteTriangularTranslation (P) (fun _ => ℂ)
    (fun _ => volume) gap f hc.measurable (fun p x y h => by
      unfold f
      rw [orbitCoordinates_depends a x y p h])
  have he : (fun z p => f z p + z p) =
      (fun z : Z => fun p => orbitCoordinates a z p / orbitCoefficient a p) := by
    funext z p
    have hn := orbitCoefficient_ne_zero ha p
    unfold f
    field_simp
    ring
  rw [he] at hp
  exact hp

/-- Integration on the unipotent orbit of a regular diagonal. -/
theorem integral_upper_orbit {a : D} (ha : Function.Injective a) {F : G → ℂ}
    (hf : Continuous F) :
    (∫ z : Z, F (diagonalUnits a * ((e).symm z : G))) =
      ‖∏ p, orbitCoefficient a p‖ ^ 2 •
        ∫ z : Z, F (((e).symm z : G)⁻¹ * diagonalUnits a * ((e).symm z : G)) := by
  let b := fun z : Z => F (diagonalUnits a *
    ((e).symm (fun p => orbitCoefficient a p * z p) : G))
  have hb : Continuous b := by
    have hc : Continuous (fun z : Z => fun p => orbitCoefficient a p * z p) :=
      continuous_pi fun p => continuous_const.mul (continuous_apply p)
    exact hf.comp (continuous_const.mul
      (continuous_subtype_val.comp ((e).symm.continuous.comp hc)))
  have hs := orbitCoordinates_shear ha
  have hi := integral_map (μ := volume) hs.measurable.aemeasurable hb.aestronglyMeasurable
  rw [hs.map_eq] at hi
  rw [integral_coordinate_mul (orbitCoefficient a) (orbitCoefficient_ne_zero ha)]
  congr 1
  refine hi.trans ?_
  have hc (z : Z) : (fun p => orbitCoefficient a p *
      (orbitCoordinates a z p / orbitCoefficient a p)) = orbitCoordinates a z := by
    funext p
    exact mul_div_cancel₀ _ (orbitCoefficient_ne_zero ha p)
  simp only [b, hc, diagonal_mul_orbitCoordinates]

open Langlands.Archimedean
open Langlands.Global.RankinSelbergGlobal.ComplexLocalWhittakerGauge (logTorus logTorus_val)

/-- The real logarithms of the diagonal moduli. -/
def logModuli (a : D) (i : Fin k) : ℝ := Real.log ‖(a i : ℂ)‖

theorem logModuli_pow (a : D) (n : ℕ) : logModuli (a^n) = (n : ℝ) • logModuli a := by
  funext i
  simp [logModuli, norm_pow, Real.log_pow]

theorem diagonalUnits_phase (a : D) :
    ∃ u : unitaryCompact ℂ k, diagonalUnits a = u.val * logTorus (logModuli a) := by
  refine ⟨⟨_, ComplexGramFormula.diagonalUnits_phaseUnit_mem a⟩, ?_⟩
  apply Units.ext
  rw [Units.val_mul, logTorus_val, diagonalUnits_val, diagonalUnits_val,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  have hp := norm_pos_iff.mpr (a i).ne_zero
  simp only [logModuli, Real.exp_log hp, ComplexGramFormula.phaseUnit_val]
  exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')).symm

theorem abelTransform_logModuli {a : D} (ha : Function.Injective a) {F : G → ℂ}
    (hf : Continuous F) (hl : ∀ g : G, ∀ u : unitaryCompact ℂ k, F (u.val * g) = F g) :
    abelTransform F (logModuli a) =
      (abelCharacter (logModuli a) * ‖∏ p, orbitCoefficient a p‖ ^ 2) •
        ∫ z : Z, F (((e).symm z : G)⁻¹ * diagonalUnits a * ((e).symm z : G)) := by
  obtain ⟨u,hu⟩ := diagonalUnits_phase a
  rw [abelTransform, mul_smul, ← integral_upper_orbit ha hf, hu]
  simp only [mul_assoc, hl]

end Langlands.KazhdanPatterson.KPArchRadial
