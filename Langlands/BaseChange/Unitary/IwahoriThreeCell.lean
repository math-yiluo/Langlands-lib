import Langlands.BaseChange.Unitary.PrincipalSeriesRevTwist

/-! # The finite rank-one cell in three unitary coordinates -/

noncomputable section

set_option autoImplicit false

open Matrix ValuativeRel

namespace Langlands.GeneralLinear

open BruhatNormalForm

variable {F : Type*} [Field F]

private def upperThree (a b c : F) : GL (Fin 3) F :=
  ⟨!![1, a, b; 0, 1, c; 0, 0, 1], !![1, -a, a * c - b; 0, 1, -c; 0, 0, 1],
    by rw [mul_fin_three, one_fin_three]; simp; ring,
    by rw [mul_fin_three, one_fin_three]; simp; ring⟩

private def lowerThree (a b c : F) : GL (Fin 3) F :=
  ⟨!![1, 0, 0; a, 1, 0; b, c, 1], !![1, 0, 0; -a, 1, 0; a * c - b, -c, 1],
    by rw [mul_fin_three, one_fin_three]; simp; ring,
    by rw [mul_fin_three, one_fin_three]; simp; ring⟩

private theorem lowerThree_val (a b c : F) :
    (lowerThree a b c).val = !![1, 0, 0; a, 1, 0; b, c, 1] := rfl

private theorem lowerThree_inv_val (a b c : F) :
    ((lowerThree a b c)⁻¹).val = !![1, 0, 0; -a, 1, 0; a * c - b, -c, 1] := rfl

private theorem upperThree_val (a b c : F) :
    (upperThree a b c).val = !![1, a, b; 0, 1, c; 0, 0, 1] := rfl

private theorem upperThree_inv_val (a b c : F) :
    ((upperThree a b c)⁻¹).val = !![1, -a, a * c - b; 0, 1, -c; 0, 0, 1] := rfl

private theorem upperThree_mem_upper (a b c : F) :
    upperThree a b c ∈ upperUnipotent 3 F := by
  rw [mem_upperUnipotent_iff]
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  · fin_cases i <;> rfl

private theorem lowerThree_eq_of_lower {g : GL (Fin 3) F}
    (hg : g ∈ lowerUnipotent 3 F) :
    g = lowerThree (g.val 1 0) (g.val 2 0) (g.val 2 1) := by
  obtain ⟨hzero, hdiag⟩ := (mem_lowerUnipotent_iff 3 F g).mp hg
  apply Units.ext
  ext i j
  rw [lowerThree_val]
  fin_cases i <;> fin_cases j <;> first | rfl | apply hdiag | exact hzero _ _ (by decide)

theorem revTwist_weylLong_three (σ : F ≃+* F) :
    revTwist σ (weylLong 3 F) = weylLong 3 F := by
  apply Units.ext
  ext i j
  rw [revTwist_entry, weylLong_inv]
  change σ (weylLong 3 F j.rev i.rev) = weylLong 3 F i j
  rw [weylLong_entry, weylLong_entry, Fin.rev_rev]
  by_cases h : j.rev = i
  · simp [h]
  · simp [h, Ne.symm h]

section Integral

variable [ValuativeRel F]

open Langlands.BaseChange.Unitary (integralMatrices mem_integralMatrices_iff)

private theorem upperThree_mem_integral {a b c : F}
    (ha : a ∈ (valuation F).integer) (hb : b ∈ (valuation F).integer)
    (hc : c ∈ (valuation F).integer) :
    upperThree a b c ∈ integralMatrices F 3 := by
  have h : a * c - b ∈ (valuation F).integer := sub_mem (mul_mem ha hc) hb
  rw [mem_integralMatrices_iff]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [upperThree_val]
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc]
  · rw [upperThree_inv_val]
    fin_cases i <;> fin_cases j <;> simp [ha, hc, h]

private theorem diagonal_mem_integral {n : ℕ} (d : Fin n → Fˣ)
    (hd : ∀ i, valuation F (d i : F) = 1) :
    Iwasawa.diagonalUnits d ∈ integralMatrices F n := by
  have h (e : Fin n → Fˣ) (he : ∀ i, valuation F (e i : F) = 1) (i j : Fin n) :
      (Iwasawa.diagonalUnits e).val i j ∈ (valuation F).integer := by
    rw [Iwasawa.diagonalUnits_val, Matrix.diagonal_apply]
    split_ifs with hij
    · exact (he i).le
    · exact zero_mem _
  rw [mem_integralMatrices_iff, ← map_inv]
  refine ⟨h d hd, h d⁻¹ fun i => ?_⟩
  simp [hd]

omit [ValuativeRel F] in
private theorem lowerThree_factor {a b c : F} (hb : b ≠ 0) (ht : b - a * c ≠ 0) :
    let d : Fin 3 → Fˣ :=
      ![-(Units.mk0 (b - a * c) ht)⁻¹, Units.mk0 (b - a * c) ht * (Units.mk0 b hb)⁻¹,
        Units.mk0 b hb]
    lowerThree a b c =
      upperThree (-c / (b - a * c)) b⁻¹ (a / b) *
        (Iwasawa.diagonalUnits d * weylLong 3 F) *
        upperThree (c / b) b⁻¹ (-a / (b - a * c)) := by
  dsimp only
  let d : Fin 3 → Fˣ :=
    ![-(Units.mk0 (b - a * c) ht)⁻¹, Units.mk0 (b - a * c) ht * (Units.mk0 b hb)⁻¹,
      Units.mk0 b hb]
  have hmiddle : (Iwasawa.diagonalUnits d * weylLong 3 F).val =
      !![0, 0, -(b - a * c)⁻¹; 0, (b - a * c) * b⁻¹, 0; b, 0, 0] := by
    ext i j
    rw [mul_weylLong_entry]
    change (Iwasawa.diagonalUnits d).val i j.rev = _
    rw [Iwasawa.diagonalUnits_val]
    fin_cases i <;> fin_cases j <;> simp [d, Fin.rev]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hmiddle, upperThree_val, upperThree_val, lowerThree_val,
    mul_fin_three, mul_fin_three]
  ext i j
  have ht' : b - c * a ≠ 0 := by rwa [mul_comm c a]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hb, ht, ht'] <;> ring

/-- In the antidiagonal unitary group of degree three, an integral lower unipotent element
has either strictly integral lower entries or a Bruhat factorization through the long Weyl
element with integral unitary upper and diagonal factors. -/
theorem lowerUnitaryThree_twoCell (σ : F ≃+* F)
    (hσlt : ∀ z, valuation F (σ z) < 1 ↔ valuation F z < 1)
    (hσle : ∀ z, valuation F (σ z) ≤ 1 ↔ valuation F z ≤ 1)
    {g : GL (Fin 3) F} (hg : g ∈ lowerUnipotent 3 F)
    (hgσ : revTwist σ g = g) (hgI : g ∈ integralMatrices F 3) :
    (∀ i j : Fin 3, j < i → valuation F (g.val i j) < 1) ∨
      ∃ l d r : GL (Fin 3) F,
        l ∈ upperUnipotent 3 F ∧ d.val.IsDiag ∧ r ∈ upperUnipotent 3 F ∧
        l ∈ integralMatrices F 3 ∧ d ∈ integralMatrices F 3 ∧ r ∈ integralMatrices F 3 ∧
        revTwist σ l = l ∧ revTwist σ d = d ∧ revTwist σ r = r ∧
        g = l * (d * weylLong 3 F) * r := by
  let a := g.val 1 0
  let b := g.val 2 0
  let c := g.val 2 1
  have hgform : g = lowerThree a b c := lowerThree_eq_of_lower hg
  have hentry (i j : Fin 3) : σ (((lowerThree a b c)⁻¹).val j.rev i.rev) =
      (lowerThree a b c).val i j := by
    rw [← revTwist_entry, ← hgform, hgσ]
  have ha : -σ c = a := by
    have h := hentry 1 0
    rw [lowerThree_inv_val, lowerThree_val] at h
    simpa [Fin.rev] using h
  have hb : σ (a * c - b) = b := by
    have h := hentry 2 0
    rw [lowerThree_inv_val, lowerThree_val] at h
    simpa [Fin.rev] using h
  have hI := (mem_integralMatrices_iff g).mp hgI
  have haI : a ∈ (valuation F).integer := hI.1 1 0
  have hbI : b ∈ (valuation F).integer := hI.1 2 0
  have hcI : c ∈ (valuation F).integer := hI.1 2 1
  by_cases hbsmall : valuation F b < 1
  · have ht : valuation F (a * c - b) < 1 := (hσlt _).mp (hb.symm ▸ hbsmall)
    have hprod : valuation F (a * c) < 1 := by
      rw [← sub_add_cancel (a * c) b]
      exact (valuation F).map_add_lt ht hbsmall
    have hcsmall : valuation F c < 1 := by
      by_contra! h
      have ha' : 1 ≤ valuation F a := by
        simpa [← ha, not_lt] using mt (hσlt c).mp (not_lt.mpr h)
      rw [map_mul] at hprod
      exact (not_lt_of_ge (by simpa only [one_mul] using mul_le_mul' ha' h)) hprod
    have hasmall : valuation F a < 1 := by
      simpa [← ha] using (hσlt c).mpr hcsmall
    left
    intro i j hij
    rw [hgform, lowerThree_val]
    fin_cases i <;> fin_cases j <;>
      first | exact hasmall | exact hbsmall | exact hcsmall | contradiction
  · have hbval : valuation F b = 1 := le_antisymm hbI (le_of_not_gt hbsmall)
    have htval : valuation F (b - a * c) = 1 := by
      have hn : valuation F (a * c - b) = 1 :=
        le_antisymm ((hσle _).mp (hb.symm ▸ hbval.le))
          (le_of_not_gt fun h => hbsmall (hb ▸ (hσlt _).mpr h))
      rw [← neg_sub (a * c) b, Valuation.map_neg, hn]
    have hb0 : b ≠ 0 := by
      intro he
      simp [he] at hbval
    have ht0 : b - a * c ≠ 0 := by
      intro he
      simp [he] at htval
    let d : Fin 3 → Fˣ :=
      ![-(Units.mk0 (b - a * c) ht0)⁻¹, Units.mk0 (b - a * c) ht0 * (Units.mk0 b hb0)⁻¹,
        Units.mk0 b hb0]
    let D := Iwasawa.diagonalUnits d
    let l := upperThree (-c / (b - a * c)) b⁻¹ (a / b)
    let r := upperThree (c / b) b⁻¹ (-a / (b - a * c))
    let s := weylLong 3 F
    have hfactor : g = l * (D * s) * r := hgform.trans (lowerThree_factor hb0 ht0)
    have hdval (i : Fin 3) : valuation F (d i : F) = 1 := by
      fin_cases i <;> simp [d, hbval, htval]
    have hl := upperThree_mem_upper (-c / (b - a * c)) b⁻¹ (a / b)
    have hr := upperThree_mem_upper (c / b) b⁻¹ (-a / (b - a * c))
    have hconj : (D * s) * r * (D * s)⁻¹ ∈ lowerUnipotent 3 F := by
      have hr' : s * r * s⁻¹ ∈ lowerUnipotent 3 F := by
        rw [mem_lowerUnipotent_iff]
        refine ⟨fun i j hij => ?_, fun i => ?_⟩
        · change ((weylLong 3 F) * r * (weylLong 3 F)⁻¹) i j = 0
          rw [weylLong_inv, weylLong_conjugate_entry]
          exact ((mem_upperUnipotent_iff 3 F r).mp hr).1 _ _ (Fin.rev_lt_rev.mpr hij)
        · change ((weylLong 3 F) * r * (weylLong 3 F)⁻¹) i i = 1
          rw [weylLong_inv, weylLong_conjugate_entry]
          exact hr.2 _
      rw [show (D * s) * r * (D * s)⁻¹ = D * (s * r * s⁻¹) * D⁻¹ by group]
      exact diagonalUnits_conj_mem_lowerUnipotent d hr'
    have hm : IsMonomial (D * s) := ⟨Fin.revPerm, d, rfl⟩
    have hsσ := revTwist_weylLong_three σ
    have hmσ : IsMonomial (revTwist σ (D * s)) := by
      obtain ⟨e, he⟩ := exists_diagonalUnits_of_isDiag
        (revTwist_isDiag σ (isDiag_diagonalUnits d))
      rw [map_mul, hsσ, he]
      exact ⟨Fin.revPerm, e, rfl⟩
    have hconjσ : revTwist σ (D * s) * revTwist σ r * (revTwist σ (D * s))⁻¹ ∈
        lowerUnipotent 3 F := by
      simpa only [map_mul, map_inv] using revTwist_mem_lowerUnipotent σ hconj
    have he : revTwist σ l * revTwist σ (D * s) * revTwist σ r = l * (D * s) * r := by
      rw [← map_mul, ← map_mul, ← hfactor, hgσ]
    obtain ⟨hlσ, hDsσ, hrσ⟩ := normalForm_unique
      (revTwist_mem_upperUnipotent σ hl) hmσ (revTwist_mem_upperUnipotent σ hr) hconjσ
      hl hm hr hconj he
    have hDσ : revTwist σ D = D := by
      rw [map_mul, hsσ] at hDsσ
      exact mul_right_cancel hDsσ
    have hbI' : b⁻¹ ∈ (valuation F).integer := by
      change valuation F b⁻¹ ≤ 1
      rw [map_inv₀, hbval, inv_one]
    have htI' : (b - a * c)⁻¹ ∈ (valuation F).integer := by
      change valuation F (b - a * c)⁻¹ ≤ 1
      rw [map_inv₀, htval, inv_one]
    refine Or.inr ⟨l, D, r, hl, isDiag_diagonalUnits d, hr, ?_, diagonal_mem_integral d hdval,
      ?_, hlσ, hDσ, hrσ, hfactor⟩
    · exact upperThree_mem_integral
        (by simpa only [div_eq_mul_inv] using mul_mem (neg_mem hcI) htI') hbI'
        (by simpa only [div_eq_mul_inv] using mul_mem haI hbI')
    · exact upperThree_mem_integral
        (by simpa only [div_eq_mul_inv] using mul_mem hcI hbI') hbI'
        (by simpa only [div_eq_mul_inv] using mul_mem (neg_mem haI) htI')

end Integral

end Langlands.GeneralLinear
