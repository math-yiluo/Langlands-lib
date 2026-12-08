import Langlands.Shimura.Unitary.HarrisSplitCartanNormalForm
import Langlands.Shimura.Unitary.SignatureEllipticStandardFrame
import Langlands.Shimura.Unitary.SignatureSimilitudeFrame

/-! # A split signature frame with the expanding eigenvalue first -/

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix Langlands.GeneralLinear

variable {r : ℕ}
local notation "N" => (r + 2)
local notation "first" => (0 : Fin N)
local notation "last" => Fin.last (r + 1)
local notation "A" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => signatureMatrix N (r + 1)
local notation "W" => wittConjugation (harrisWitt_indices_ne r)
private abbrev coord (i : Fin N) : Fin N → ℂ := Pi.single i 1

private def wittScale (r : ℕ) (i : Fin (r + 2)) : ℂˣ :=
  if i = Fin.last (r + 1) then Units.mk0 ((1 : ℂ) / 2) (by norm_num) else 1

private def wittNormalFrame (r : ℕ) : GeneralLinear (r + 2) ℂ :=
  harrisWittMatrixUnit r * Iwasawa.diagonalUnits (wittScale r)

private theorem wittNormalFrame_column (i : Fin N) :
    (wittNormalFrame r : A) *ᵥ coord i =
      if i = first then coord first + coord last
      else if i = last then (1 / 2 : ℂ) • (coord first - coord last) else coord i := by
  have hab := harrisWitt_indices_ne r
  have hW (x : Fin N → ℂ) : (harrisWittMatrixUnit r : A) *ᵥ x = wittBasis hab x := by
    change Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm (wittBasis hab).toLinearMap) x = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  change ((harrisWittMatrixUnit r : A) * (Iwasawa.diagonalUnits (wittScale r)).val) *ᵥ coord i = _
  rw [← mulVec_mulVec, Iwasawa.diagonalUnits_val, diagonal_mulVec_single, mul_one, hW]
  by_cases h₁ : i = first
  · subst i
    rw [ite_eq_left rfl]
    funext j
    by_cases hj₁ : j = first
    · subst j; simp [wittBasis, wittScale, hab, hab.symm]
    by_cases hj₂ : j = last
    · subst j; simp [wittBasis, wittScale, hab, hab.symm]
    · simp [wittBasis, wittScale, hab, hj₁, hj₂]
  by_cases h₂ : i = last
  · subst i
    rw [ite_eq_right hab.symm, ite_eq_left rfl]
    funext j
    by_cases hj₁ : j = first
    · subst j; simp [wittBasis, wittScale, hab]
    by_cases hj₂ : j = last
    · subst j; simp [wittBasis, wittScale, hab, hab.symm]
    · simp [wittBasis, wittScale, hj₁, hj₂]
  · rw [ite_eq_right h₁, ite_eq_right h₂]
    funext j
    by_cases hj₁ : j = first
    · subst j; simp [wittBasis, wittScale, h₁, h₂]
    by_cases hj₂ : j = last
    · subst j; simp [wittBasis, wittScale, h₁, h₂, hab.symm]
    · simp [wittBasis, wittScale, h₂, hj₁, hj₂]

private theorem wittNormalFrame_gram (z : Fin N → ℂ)
    (h₁ : Complex.normSq (z first) ≠ 1) (h₂ : Complex.normSq (z last) ≠ 1)
    (hpair : ∀ i, Complex.normSq (z i) ≠ 1 → i = first ∨ i = last) :
    (wittNormalFrame r : A)ᴴ * J * (wittNormalFrame r : A) = similitudeFrameGram 1 z := by
  have hab := harrisWitt_indices_ne r
  have hmiddle (i : Fin N) (hi₁ : i ≠ first) (hi₂ : i ≠ last) : Complex.normSq (z i) = 1 := by
    by_contra h
    exact (hpair i h).elim hi₁ hi₂
  have hlt (i : Fin N) (hi : i ≠ last) : i.val < r + 1 := by
    have hn : i.val ≠ r + 1 := fun h => hi (Fin.ext h)
    omega
  refine Matrix.ext fun i j => ?_
  rw [← single_dotProduct_mulVec_single ((wittNormalFrame r : A)ᴴ * J * (wittNormalFrame r : A)) i j,
    dotProduct_gram_mulVec,
    wittNormalFrame_column, wittNormalFrame_column]
  simp only [similitudeFrameGram, Matrix.of_apply]
  by_cases hi₁ : i = first <;> by_cases hi₂ : i = last <;>
    by_cases hj₁ : j = first <;> by_cases hj₂ : j = last
  all_goals try exact (hab (hi₁.symm.trans hi₂)).elim
  all_goals try exact (hab (hj₁.symm.trans hj₂)).elim
  all_goals simp_all [mulVec_add, mulVec_sub, mulVec_smul,
    star_add, star_sub, star_smul, Pi.star_single, dotProduct_add,
    dotProduct_sub, dotProduct_smul, signatureMatrix]
  all_goals norm_num [Pi.single_apply, eq_comm]

private theorem exists_ordered_pair_permutation {a b : Fin N} (hab : a ≠ b) :
    ∃ e : Equiv.Perm (Fin N), e first = a ∧ e last = b := by
  let p := Equiv.swap first a
  let j := p.symm b
  have h : j ≠ first := by
    intro hj
    have hb : b = a := by
      rw [← p.apply_symm_apply b, show p.symm b = first from hj]
      simp [p]
    exact hab hb.symm
  let e := (Equiv.swap last j).trans p
  refine ⟨e, ?_, ?_⟩
  · simp [e, p, Equiv.swap_apply_of_ne_of_ne (harrisWitt_indices_ne r) h.symm]
  · simp [e, j]

/-- A semisimple signature-unitary matrix with an off-unit-circle eigenvalue has
an ordered split representative in the Witt coordinates. -/
def HarrisRankOneSplitFrameStatement : Prop :=
  ∀ (X : A), Xᴴ * J * X = J → Module.End.IsSemisimple X.toLin' →
    (∃ z ∈ X.charpoly.roots, Complex.normSq z ≠ 1) →
    ∃ (q : signatureUnitary N (r + 1)) (z : Fin N → ℂ),
      X * q.val.val = q.val.val * W (diagonal z) ∧
      1 < ‖z first‖ ∧ star (z first) * z last = 1 ∧
      ∀ i, i ≠ first → i ≠ last → ‖z i‖ = 1

theorem harrisRankOneSplitFrame : HarrisRankOneSplitFrameStatement (r := r) := by
  intro X hX hss hsplit
  have hform : Xᴴ * J * X = (1 : ℂ) • J := by simpa using hX
  obtain ⟨U, z, hU⟩ := exists_eigenframe_of_isSemisimple X hss
  obtain ⟨w, hw, hwne⟩ := hsplit
  obtain ⟨a₀, ha₀⟩ := exists_eq_of_mem_charpoly_roots U hU hw
  have h₀ : Complex.normSq (z a₀) ≠ 1 := ha₀ ▸ hwne
  have hgt : ∃ a : Fin N, 1 < Complex.normSq (z a) := by
    by_cases ha : 1 < Complex.normSq (z a₀)
    · exact ⟨a₀, ha⟩
    obtain ⟨b, _, _, _, hab, _⟩ := exists_hyperbolic_partner (r := r + 1) (le_refl N)
      one_ne_zero hform U hU h₀
    have he := congrArg Complex.normSq hab
    simp only [map_mul, Complex.star_def, Complex.normSq_conj, Complex.ofReal_one, Complex.normSq_one] at he
    refine ⟨b, ?_⟩
    by_contra! hle
    have hh := mul_le_mul_of_nonneg_left hle (Complex.normSq_nonneg (z a₀))
    have ha' : Complex.normSq (z a₀) < 1 := lt_of_le_of_ne (le_of_not_gt ha) h₀
    linarith
  obtain ⟨a, ha⟩ := hgt
  obtain ⟨b, hba, hb, _, hrel, hpair⟩ := exists_hyperbolic_partner (r := r + 1) (le_refl N)
    one_ne_zero hform U hU ha.ne'
  obtain ⟨e, e₀, e₁⟩ := exists_ordered_pair_permutation hba.symm
  let z' := z ∘ e
  let U' := U * signaturePermutationUnit e
  have hU' : X * (U' : A) = (U' : A) * diagonal z' := by
    change X * ((U : A) * (signaturePermutationUnit e).val) = _
    rw [← mul_assoc, hU, mul_assoc, diagonal_mul_signaturePermutationUnit, ← mul_assoc]
    rfl
  have haz : Complex.normSq (z' first) ≠ 1 := by simpa [z', e₀] using ha.ne'
  have hbz : Complex.normSq (z' last) ≠ 1 := by simpa [z', e₁] using hb
  have hz (i : Fin N) (hi : Complex.normSq (z' i) ≠ 1) : i = first ∨ i = last := by
    rcases hpair (e i) hi with he | he
    · exact Or.inl (e.injective (he.trans e₀.symm))
    · exact Or.inr (e.injective (he.trans e₁.symm))
  obtain ⟨U₁, hU₁, hGram⟩ := exists_similitudeFrame (r := r + 1) (le_refl N) one_ne_zero hform U' hU'
    (Or.inr ⟨first, haz⟩)
  let V := wittNormalFrame r
  let Q := U₁ * V⁻¹
  have hQ : Q ∈ signatureUnitary N (r + 1) :=
    mem_signatureUnitary_of_gram_eq V U₁ (hGram.trans (wittNormalFrame_gram z' haz hbz hz).symm)
  refine ⟨⟨Q, hQ⟩, z', ?_, ?_, ?_, ?_⟩
  · have hV : (V : A) * diagonal z' = W (diagonal z') * (V : A) := by
      rw [harrisWittConjugation_eq]
      let C := (Iwasawa.diagonalUnits (wittScale r)).val
      let B := harrisWittMatrixUnit r
      change ((B : A) * C) * diagonal z' = ((B : A) * diagonal z' * (↑B⁻¹ : A)) * ((B : A) * C)
      have hc : C * diagonal z' = diagonal z' * C := by
        simp only [C, Iwasawa.diagonalUnits_val, diagonal_mul_diagonal]
        exact congrArg diagonal (funext fun _ => mul_comm _ _)
      calc
        _ = (B : A) * (diagonal z' * C) := by rw [mul_assoc, hc]
        _ = _ := by simp only [mul_assoc]; rw [← mul_assoc (↑B⁻¹ : A) (B : A), B.inv_mul, one_mul]
    have he : (↑V⁻¹ : A) * W (diagonal z') = diagonal z' * (↑V⁻¹ : A) := by
      calc
        _ = (↑V⁻¹ : A) * (W (diagonal z') * ((V : A) * ↑V⁻¹)) := by rw [V.mul_inv, mul_one]
        _ = (↑V⁻¹ : A) * (((V : A) * diagonal z') * ↑V⁻¹) := by
          rw [← mul_assoc (W (diagonal z')), ← hV]
        _ = _ := by
          rw [← mul_assoc (↑V⁻¹ : A), ← mul_assoc (↑V⁻¹ : A), V.inv_mul, one_mul]
    change X * ((U₁ : A) * (↑V⁻¹ : A)) = ((U₁ : A) * (↑V⁻¹ : A)) * W (diagonal z')
    rw [← mul_assoc, hU₁, mul_assoc, mul_assoc, he]
  · have hn : 1 < Complex.normSq (z' first) := by simpa [z', e₀] using ha
    rw [← Complex.sq_norm] at hn
    nlinarith [norm_nonneg (z' first)]
  · simpa [z', e₀, e₁] using hrel
  · intro i hi hj
    have hm : Complex.normSq (z' i) = 1 := by
      by_contra hn
      exact (hz i hn).elim hi hj
    rw [← Complex.sq_norm] at hm
    nlinarith [norm_nonneg (z' i)]

end Langlands.Shimura
