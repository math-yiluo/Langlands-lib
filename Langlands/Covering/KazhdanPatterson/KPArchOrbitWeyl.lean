import Langlands.Covering.KazhdanPatterson.KPArchOrbitCoordinates
import Langlands.BaseChange.WeylDiscriminantEigenvalues

/-! # Complex Weyl normalization of the unipotent orbit integral -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.GeneralLinear Langlands.GeneralLinear.Iwasawa Langlands.BaseChange
open Langlands.Archimedean Finset MeasureTheory
open scoped Matrix.Norms.Operator

variable {k : ℕ}
local notation "G" => Langlands.GeneralLinear k ℂ
local notation "P" => UpperEntryPair k
local notation "Z" => UpperEntryPair k → ℂ
local notation "D" => Fin k → ℂˣ

private theorem prod_offDiag_upper (f : Fin k × Fin k → ℝ) :
    (∏ p ∈ (univ : Finset (Fin k)).offDiag, f p) =
      ∏ p : P, f p.val * f p.val.swap := by
  let s := univ.filter (fun p : Fin k × Fin k => p.1 < p.2)
  let t := univ.filter (fun p : Fin k × Fin k => p.2 < p.1)
  have hu : (univ : Finset (Fin k)).offDiag = s ∪ t := by
    ext p
    simp [s,t]
  have hd : Disjoint s t := by
    simp only [disjoint_left, s, t, mem_filter]
    exact fun _ h h' => h.2.not_gt h'.2
  have he : (∏ p ∈ t, f p) = ∏ p ∈ s, f p.swap := by
    apply prod_bij' (fun p _ => p.swap) (fun p _ => p.swap) <;> simp [s,t]
  rw [hu, prod_union hd, he, ← prod_mul_distrib]
  exact prod_subtype s (by simp [s]) (fun p => f p * f p.swap)

private theorem prod_upper_pairs (x : Fin k → ℝ) :
    (∏ p : P, x p.1.2 * x p.1.1) = (∏ i, x i) ^ (k-1) := by
  rw [← prod_pairs_mul, ← prod_subtype (univ.filter fun p : Fin k × Fin k => p.1 < p.2)
    (by simp) (fun p => x p.2 * x p.1), prod_filter, Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  rw [← prod_filter]
  congr 1
  ext j
  simp

private theorem norm_ratio_pair (a b : ℂˣ) :
    ‖1 - (a : ℂ) / b‖ * ‖1 - (b : ℂ) / a‖ =
      (‖(b : ℂ)‖ * ‖(a : ℂ)‖)⁻¹ * ‖(a : ℂ)‖^2 * ‖1 - (b : ℂ) / a‖^2 := by
  rw [one_sub_div b.ne_zero, one_sub_div a.ne_zero, norm_div, norm_div,
    norm_sub_rev (b : ℂ) (a : ℂ)]
  have ha := norm_ne_zero_iff.mpr a.ne_zero
  have hb := norm_ne_zero_iff.mpr b.ne_zero
  field_simp

theorem norm_weylDiscriminant_eq_abelCharacter (a : D) :
    ‖weylDiscriminant (diagonalUnits a)‖ =
      abelCharacter (logModuli a) * ‖∏ p, orbitCoefficient a p‖ ^ 2 := by
  have he (i : Fin k) : ‖expDiagonal (logModuli a) i‖ = ‖(a i : ℂ)‖ := by
    rw [expDiagonal, logModuli, Real.exp_log (norm_pos_iff.mpr (a i).ne_zero),
      Complex.norm_real, Real.norm_eq_abs, abs_norm]
  have hc (p : P) : orbitCoefficient a p = 1 - (a p.1.2 : ℂ) / a p.1.1 := by
    simp [orbitCoefficient, ComplexExceptional.entryScale, div_eq_inv_mul]
  rw [weylDiscriminant_diagonalUnits, norm_prod, prod_offDiag_upper]
  simp only [Prod.fst_swap, Prod.snd_swap, norm_ratio_pair, abelCharacter, norm_prod, he, hc]
  rw [prod_mul_distrib, prod_mul_distrib, prod_inv_distrib,
    prod_upper_pairs (fun i => ‖(a i : ℂ)‖), prod_pow, prod_pow]

/-- Conjugating a diagonal by upper unipotents and integrating in entry coordinates. -/
def upperOrbital (F : G → ℂ) (a : D) : ℂ :=
  ∫ z : Z, F (((upperEntryCoordinates k).symm z : G)⁻¹ * diagonalUnits a *
    ((upperEntryCoordinates k).symm z : G))

theorem weyl_upperOrbital {a : D} (ha : Function.Injective a) {F : G → ℂ} (hf : Continuous F)
    (hl : ∀ g : G, ∀ u : unitaryCompact ℂ k, F (u.val * g) = F g) :
    (‖weylDiscriminant (diagonalUnits a)‖ : ℂ) * upperOrbital F a =
      abelTransform F (logModuli a) := by
  rw [norm_weylDiscriminant_eq_abelCharacter, ← Complex.real_smul,
    abelTransform_logModuli ha hf hl, upperOrbital]

end Langlands.KazhdanPatterson.KPArchRadial
