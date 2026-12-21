import Langlands.Endoscopy.EllipticSL2.ConjugacyProof
import Langlands.Endoscopy.EllipticSL2.Local
import Mathlib.Algebra.Order.Ring.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Quadratic signs on a regular elliptic trace fibre -/

noncomputable section

open Matrix (GeneralLinearGroup)
open Matrix.SpecialLinearGroup (toGL)
open scoped MatrixGroups QuadraticAlgebra
open Langlands.LocalClassField

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [Field F] {d : F} [Fact (¬ IsSquare d)]

private theorem quotient_sign
    (hi : (Units.map (Algebra.norm F (S := Extension d))).range.index = 2) :
    ∃ e : (Fˣ ⧸ (Units.map (Algebra.norm F (S := Extension d))).range) ≃* ℤˣ,
      ∀ t : Fˣ, ((e (QuotientGroup.mk t) : ℤ) : ℂ) = normSign (Extension d) t := by
  let N := (Units.map (Algebra.norm F (S := Extension d))).range
  have hN : Nat.card (Fˣ ⧸ N) = 2 := hi
  have hZ : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
  let e := mulEquivOfPrimeCardEq hN hZ
  refine ⟨e, fun t => ?_⟩
  have he : e (QuotientGroup.mk t) = 1 ↔ t ∈ N := by
    rw [← map_one e, e.injective.eq_iff, QuotientGroup.eq_one_iff]
  unfold normSign
  split_ifs with ht
  · rw [he.mpr ht]
    simp
  · have hn := (Int.units_eq_one_or _).resolve_left (mt he.mp ht)
    rw [hn]
    simp

/-- The first row of `gγ = δg` gives the norm after eliminating `δ₀₀`. -/
private theorem entry_of_transporter {z : Torus d} (hb : z.val.val.im ≠ 0)
    {δ : SL(2, F)} {g : GL (Fin 2) F} (hg : g * toGL (embed d z) * g⁻¹ = toGL δ) :
    δ.val 0 1 ≠ 0 ∧
    (δ.val 0 1 / z.val.val.im) * (GeneralLinearGroup.det g : F) =
      g.val 0 0 ^ 2 - d * g.val 0 1 ^ 2 ∧
    classSign z δ = normSign (Extension d) (GeneralLinearGroup.det g) := by
  have hm : g.val * (embed d z).val = δ.val * g.val :=
    congrArg Units.val (mul_inv_eq_iff_eq_mul.mp hg)
  have h₀ := congrArg (fun M => M 0 0) hm
  have h₁ := congrArg (fun M => M 0 1) hm
  simp [embed_val, matrix_apply, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
  have he : (δ.val 0 1 / z.val.val.im) * (GeneralLinearGroup.det g : F) =
      g.val 0 0 ^ 2 - d * g.val 0 1 ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hb, GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    linear_combination g.val 0 1 * h₀ - g.val 0 0 * h₁
  let w : Extension d := ⟨g.val 0 0, g.val 0 1⟩
  have hw : w ≠ 0 := by
    intro h
    have hx : g.val 0 0 = 0 := congrArg QuadraticAlgebra.re h
    have hy : g.val 0 1 = 0 := congrArg QuadraticAlgebra.im h
    exact GeneralLinearGroup.det_ne_zero g (by simp [Matrix.det_fin_two, hx, hy])
  let n := Units.map (Algebra.norm F (S := Extension d)) (Units.mk0 w hw)
  have hn : (n : F) = (δ.val 0 1 / z.val.val.im) * (GeneralLinearGroup.det g : F) := by
    rw [he]
    exact algebra_norm_quadraticAlgebra d w
  have hq : δ.val 0 1 ≠ 0 := fun h => n.ne_zero (by simp [hn, h])
  refine ⟨hq, he, ?_⟩
  let N := (Units.map (Algebra.norm F (S := Extension d))).range
  let r := Units.mk0 _ (div_ne_zero hq hb)
  have hmem : r * GeneralLinearGroup.det g ∈ N := ⟨Units.mk0 w hw, Units.ext hn⟩
  have hr : r ∈ N ↔ GeneralLinearGroup.det g ∈ N :=
    ⟨fun h => (N.mul_mem_cancel_left h).mp hmem,
     fun h => (N.mul_mem_cancel_right h).mp hmem⟩
  rw [classSign, dite_eq_left (div_ne_zero hq hb), normSign, normSign]
  classical
  exact if_congr hr rfl rfl

private theorem sign_of_entry {z : Torus d} (hb : z.val.val.im ≠ 0) {δ : SL(2, F)}
    (t : Fˣ) (h : δ.val 0 1 = (t : F) * z.val.val.im) :
    classSign z δ = normSign (Extension d) t := by
  unfold classSign
  rw [h, mul_div_cancel_right₀ _ hb, dite_eq_left t.ne_zero,
    show Units.mk0 (t : F) t.ne_zero = t from Units.ext rfl]

/-- Index two is the only local input to the classification by an entry. -/
theorem localClasses_of_index [CharZero F]
    (hi : (Units.map (Algebra.norm F (S := Extension d))).range.index = 2) :
    LocalClasses d := by
  obtain ⟨e, he⟩ := quotient_sign hi
  refine ⟨⟨e, he⟩, ?_⟩
  intro z hb γ fibre
  obtain ⟨-, horbit, ⟨label, -, hlabel, hconj⟩, -⟩ := conjugacy.{0, 0} F d z hb
  have hsign (δ : fibre) : classSign z δ.val = ((e (label δ) : ℤ) : ℂ) := by
    obtain ⟨g, hg⟩ := (horbit δ.val).mp δ.property
    rw [hlabel δ g hg, he]
    exact (entry_of_transporter hb hg).2.2
  have hclass (δ δ' : fibre) : classSign z δ.val = classSign z δ'.val ↔ IsConj δ.val δ'.val := by
    rw [hsign, hsign, Int.cast_inj, Units.val_inj, e.injective.eq_iff, hconj]
  have hscale (t : Fˣ) : (scaled z t).val.trace = γ.val.trace ∧
      classSign z (scaled z t) = normSign (Extension d) t := by
    refine ⟨?_, sign_of_entry hb t rfl⟩
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
    rfl
  refine ⟨?_, hclass, hscale, ?_, ?_⟩
  · intro δ
    obtain ⟨g, hg⟩ := (horbit δ.val).mp δ.property
    exact ⟨(entry_of_transporter hb hg).1, fun _ hk => (entry_of_transporter hb hk).2⟩
  · intro t ht δ
    have hbase : classSign z γ = 1 := by
      rw [sign_of_entry hb (1 : Fˣ) (by rw [Units.val_one, one_mul]; rfl)]
      simp [normSign]
    have ht' : normSign (Extension d) t = -1 := by rw [normSign, ite_eq_right ht]
    have hδ : classSign z δ.val = 1 ∨ classSign z δ.val = -1 := by
      rw [hsign]
      rcases Int.units_eq_one_or (e (label δ)) with h | h <;> simp [h]
    rw [← hclass ⟨γ, rfl⟩ δ, ← hclass ⟨scaled z t, (hscale t).1⟩ δ]
    change classSign z γ = classSign z δ.val ↔ ¬ classSign z (scaled z t) = classSign z δ.val
    rw [hbase, (hscale t).2, ht']
    rcases hδ with h | h <;> norm_num [h]
  · apply sign_of_entry hb (-1)
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl, Units.val_neg, Units.val_one, neg_one_mul]
    rfl

/-- For real nonsquare `d`, the nonzero values of `x² - d y²` are the positive reals. -/
theorem real_norm_range (d : ℝ) [Fact (¬ IsSquare d)] :
    (Units.map (Algebra.norm ℝ (S := Extension d))).range = Units.posSubgroup ℝ := by
  have hd : d < 0 := lt_of_not_ge (mt Real.isSquare_iff.mpr Fact.out)
  ext t
  rw [Units.mem_posSubgroup]
  constructor
  · rintro ⟨w, rfl⟩
    refine lt_of_le_of_ne ?_ (Ne.symm (Units.ne_zero _))
    rw [Units.coe_map, algebra_norm_quadraticAlgebra]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hd.le (sq_nonneg _)).trans (sq_nonneg _))
  · intro ht
    obtain ⟨x, hx⟩ := Real.isSquare_iff.mpr ht.le
    have hx0 : x ≠ 0 := fun h => t.ne_zero (by simp [hx, h])
    have hw : (⟨x, 0⟩ : Extension d) ≠ 0 := fun h => hx0 (congrArg QuadraticAlgebra.re h)
    refine ⟨Units.mk0 _ hw, Units.ext ?_⟩
    rw [Units.coe_map, Units.val_mk0, algebra_norm_quadraticAlgebra]
    simpa [sq] using hx.symm

private theorem opposite_rotations :
    ∃ z : Torus (-1 : ℝ), z.val.val.re = 0 ∧ z.val.val.im = 1 ∧
      ¬ IsConj (embed _ z) (embed _ z)⁻¹ := by
  have : Fact (¬ IsSquare (-1 : ℝ)) := ⟨by rw [Real.isSquare_iff]; norm_num⟩
  have hw : (⟨0, 1⟩ : Extension (-1 : ℝ)) ≠ 0 :=
    fun h => one_ne_zero (congrArg QuadraticAlgebra.im h : (1 : ℝ) = 0)
  let z : Torus (-1 : ℝ) := ⟨Units.mk0 _ hw, by
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    rw [Units.coe_map, Units.val_mk0, algebra_norm_quadraticAlgebra]
    norm_num⟩
  refine ⟨z, rfl, rfl, ?_⟩
  rw [(conjugacy.{0, 0} ℝ (-1) z (show (1 : ℝ) ≠ 0 from one_ne_zero)).2.2.2,
    real_norm_range, Units.mem_posSubgroup]
  norm_num

/-- The two local rational classes, their entry signs and the local character comparisons. -/
theorem localStatement : LocalStatement := by
  refine ⟨?_, ?_, opposite_rotations⟩
  · intro F _ _ _ _ _ d _
    refine ⟨localClasses_of_index (index_range_norm_eq_two
      (Algebra.IsQuadraticExtension.finrank_eq_two F (Extension d))), ?_⟩
    intro hd t
    apply normSign_eq_hilbertSymbol (isQuadraticInvolution_quadraticAlgebraConj hd)
    rw [QuadraticAlgebra.omega_mul_omega_eq_add, zero_smul, add_zero,
      Algebra.algebraMap_eq_smul_one, Units.val_mk0]
  · intro d _
    refine ⟨localClasses_of_index ?_, ?_⟩
    · rw [real_norm_range, Units.index_posSubgroup]
    · intro t
      classical
      unfold normSign
      exact if_congr (by rw [real_norm_range, Units.mem_posSubgroup]) rfl rfl

end Langlands.Endoscopy.EllipticSL2
