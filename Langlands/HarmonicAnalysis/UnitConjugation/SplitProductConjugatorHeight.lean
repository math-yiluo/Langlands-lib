import Langlands.HarmonicAnalysis.UnitConjugation.SplitAdjointDiscriminant
import Langlands.HarmonicAnalysis.UnitConjugation.SplitCartanConjugatorHeight

/-! # Controlled conjugators of split diagonal tuples -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open HarishChandraSchwartz Matrix

universe u v

variable {F : Type u} [NormedField F] {ι : Type v} [Fintype ι]

/-- A regular diagonal tuple with distinct entries in each factor and a bounded
conjugate has a conjugator with entry bounds in terms of the adjoint discriminant. -/
def SplitProductConjugatorHeightProperty (F : Type u) [NormedField F]
    (ι : Type v) [Fintype ι] : Prop :=
  ∀ (d : ι → ℕ) (a : ∀ i, Fin (d i) → F), (∀ i, Function.Injective (a i)) →
    let P := SplitMatrixProduct F d
    let D : P := fun i => diagonal (a i)
    D ∈ regularSet F P →
    ∀ (g : Pˣ) (R : ℝ), 1 ≤ R → (∀ i j, ‖a i j‖ ≤ R) →
      let Y := (g : P) * D * ((g⁻¹ : Pˣ) : P)
      (∀ i j k, ‖Y i j k‖ ≤ R) →
      let B := (max 1 (R ^ (Fintype.card (SplitMatrixEntry d) + 1) / ‖adjointEta F D‖)) ^
        Finset.univ.sup d
      ∃ h : Pˣ, (h : P) * D * ((h⁻¹ : Pˣ) : P) = Y ∧
        ∀ i j k, ‖(h : P) i j k‖ ≤ B ∧ ‖((h⁻¹ : Pˣ) : P) i j k‖ ≤ B

/-- Over an ultrametric normed field, a regular diagonal tuple with distinct entries in
each factor and a conjugate with entries of norm at most `R ≥ 1` has a conjugator whose
entries and inverse entries have norm at most
`(max 1 (R ^ (N + 1) / ‖adjointEta F D‖)) ^ m`, where `N` is the total number of matrix
entries and `m` is the largest factor size. -/
def SplitProductConjugatorHeightStatement (F : Type u) [NormedField F] [IsUltrametricDist F]
    (ι : Type v) [Fintype ι] : Prop :=
  ∀ (d : ι → ℕ) (a : ∀ i, Fin (d i) → F), (∀ i, Function.Injective (a i)) →
    let P := SplitMatrixProduct F d
    let D : P := fun i => diagonal (a i)
    D ∈ regularSet F P →
    ∀ (g : Pˣ) (R : ℝ), 1 ≤ R → (∀ i j, ‖a i j‖ ≤ R) →
      let Y := (g : P) * D * ((g⁻¹ : Pˣ) : P)
      (∀ i j k, ‖Y i j k‖ ≤ R) →
      let B := (max 1 (R ^ (Fintype.card (SplitMatrixEntry d) + 1) / ‖adjointEta F D‖)) ^
        Finset.univ.sup d
      ∃ h : Pˣ, (h : P) * D * ((h⁻¹ : Pˣ) : P) = Y ∧
        ∀ i j k, ‖(h : P) i j k‖ ≤ B ∧ ‖((h⁻¹ : Pˣ) : P) i j k‖ ≤ B

theorem splitProductConjugatorHeight [IsUltrametricDist F] :
    SplitProductConjugatorHeightStatement F ι := by
  classical
  intro d a ha P D hReg g R hR hA Y hY B
  let N := Fintype.card (SplitMatrixEntry d)
  let δ := ‖adjointEta F D‖ / R ^ N
  have hδ : 0 < δ := div_pos (norm_pos_iff.mpr hReg)
    (pow_pos (zero_lt_one.trans_le hR) _)
  have hGap (i : ι) (j k : Fin (d i)) (hjk : j ≠ k) : δ ≤ ‖a i j - a i k‖ :=
    splitAdjointDiscriminant_div_le_gap a R hR hA hReg ⟨i, j, k⟩
      (sub_ne_zero.mpr ((ha i).ne hjk))
  have hRdiv : R / δ = R ^ (N + 1) / ‖adjointEta F D‖ := by
    dsimp [δ]
    rw [div_div_eq_mul_div, pow_succ']
  let Q := max 1 (R / δ)
  have hQ : 1 ≤ Q := le_max_left _ _
  have hB : B = Q ^ Finset.univ.sup d := by simp only [B, Q, hRdiv, N]
  let M (i : ι) := Matrix (Fin (d i)) (Fin (d i)) F
  have hAt (i : ι) : ∃ h : (M i)ˣ,
      (h : M i) * diagonal (a i) * ((h⁻¹ : (M i)ˣ) : M i) = Y i ∧
      ∀ j k, ‖(h : M i) j k‖ ≤ B ∧ ‖((h⁻¹ : (M i)ˣ) : M i) j k‖ ≤ B := by
    let gᵢ := MulEquiv.piUnits g i
    by_cases hi : d i = 0
    · refine ⟨gᵢ, rfl, fun j _ => ?_⟩
      exact ((Nat.not_lt_zero j.val) (hi ▸ j.isLt)).elim
    · let : Nonempty (Fin (d i)) := ⟨⟨0, Nat.pos_of_ne_zero hi⟩⟩
      obtain ⟨h, hEq, hNorm⟩ := splitCartanConjugatorHeight (F := F) (ι := Fin (d i)) gᵢ (a i)
        R δ hR hδ (hA i) (hGap i) (show entryNorm (Y i) ≤ R from entryNorm_le (hY i))
      have hSize : glNorm h ≤ B := hNorm.trans (by
        apply max_le
        · rw [hB]
          exact one_le_pow₀ hQ
        · rw [hB]
          simp only [Fintype.card_fin]
          have hpow : d i - 1 ≤ Finset.univ.sup d :=
            (Nat.sub_le _ _).trans (Finset.le_sup (Finset.mem_univ i))
          exact (pow_le_pow_left₀ (div_nonneg (zero_le_one.trans hR) hδ.le) (le_max_right _ _) _).trans
            (pow_le_pow_right₀ hQ hpow))
      exact ⟨h, hEq, fun j k => ⟨(norm_le_glNorm h j k).trans hSize,
        (norm_inv_le_glNorm h j k).trans hSize⟩⟩
  choose h hEq hNorm using hAt
  exact ⟨MulEquiv.piUnits.symm h, funext hEq, hNorm⟩

end Langlands.HarmonicAnalysis.UnitConjugation
