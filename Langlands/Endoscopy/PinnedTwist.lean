import Langlands.Endoscopy.GLTwist
import Langlands.Representation.Whittaker.UpperUnipotentCharacterFactorization
import Langlands.Representation.Whittaker.EntrywiseCharacter
import Langlands.Representation.Whittaker.GeneralLinear
import Langlands.HarmonicAnalysis.CharacterTransport

/-! # The signed twist on the standard upper unipotent subgroup -/

noncomputable section
namespace Langlands.Endoscopy
open BaseChange Shimura.KottwitzDual GeneralLinear GeneralLinear.UpperUnipotent
open Whittaker Whittaker.UpperUnipotentCharacter HarmonicAnalysis

universe u v
variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) {n : ℕ}

theorem glTwist_entry (g : Langlands.GeneralLinear n E) (i j : Fin n) :
    glTwist σ n hσ g i j = (-1 : E) ^ i.val * (-1 : E) ^ j.val * σ (g⁻¹ j.rev i.rev) := by
  change (signedAntidiagonal n E * ((entrywiseAut σ n g)⁻¹).val.transpose *
    (signedAntidiagonal n E).transpose) i j = _
  rw [← map_inv, Matrix.mul_apply, Fintype.sum_eq_single j.rev]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single i.rev]
    · simp only [Matrix.transpose_apply, signedAntidiagonal, ite_true]
      change (-1 : E) ^ i.val * σ (g⁻¹ j.rev i.rev) * (-1) ^ j.val = _
      ring
    · intro k hk
      simp [signedAntidiagonal, hk]
  · intro k hk
    simp [signedAntidiagonal, hk]

private theorem sign_square (k : ℕ) : (-1 : E) ^ k * (-1 : E) ^ k = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem glTwist_mem_upper (g : upperUnipotent n E) :
    glTwist σ n hσ g.val ∈ upperUnipotent n E := by
  constructor
  · intro i j h
    change j < i at h
    rw [glTwist_entry]
    change _ * σ ((g⁻¹).val j.rev i.rev) = 0
    rw [entry_eq_zero _ (Fin.rev_lt_rev.mpr h), map_zero, mul_zero]
  · intro i
    rw [glTwist_entry]
    change _ * σ ((g⁻¹).val i.rev i.rev) = 1
    rw [entry_diag, map_one, mul_one, sign_square]

/-- The involution induced by the signed twist on the standard unipotent radical. -/
def upperTwist (n : ℕ) : upperUnipotent n E ≃* upperUnipotent n E where
  toFun g := ⟨_, glTwist_mem_upper σ hσ g⟩
  invFun g := ⟨_, glTwist_mem_upper σ hσ g⟩
  left_inv g := Subtype.ext (glTwist_glTwist σ n hσ g.val)
  right_inv g := Subtype.ext (glTwist_glTwist σ n hσ g.val)
  map_mul' g k := Subtype.ext (map_mul (glTwist σ n hσ) g.val k.val)

private theorem adjacent_sign (i : Fin n) :
    (-1 : E) ^ i.castSucc.val * (-1 : E) ^ i.succ.val = -1 := by
  rw [Fin.val_castSucc, Fin.val_succ, pow_succ, ← mul_assoc, sign_square, one_mul]

theorem upperTwist_entry (g : upperUnipotent (n + 1) E) (i : Fin n) :
    (upperTwist σ hσ (n + 1) g).val i.castSucc i.succ = σ (g.val i.rev.castSucc i.rev.succ) := by
  change glTwist σ (n + 1) hσ g.val _ _ = _
  rw [glTwist_entry, adjacent_sign, Fin.rev_succ, Fin.rev_castSucc]
  change -1 * σ ((g⁻¹).val i.rev.castSucc i.rev.succ) = _
  rw [inv_adjacent_entry, map_neg, neg_one_mul, neg_neg]

theorem upperTwist_sum (g : upperUnipotent (n + 1) E) :
    (∑ i : Fin n, (upperTwist σ hσ (n + 1) g).val i.castSucc i.succ) =
      σ (∑ i : Fin n, g.val i.castSucc i.succ) := by
  simp only [upperTwist_entry, map_sum]
  exact Equiv.sum_comp Fin.revPerm (fun i : Fin n => σ (g.val i.castSucc i.succ))

theorem entrywiseCharacter_upperTwist (ψ : AddChar E ℂ) (hψ : ∀ x, ψ (σ x) = ψ x)
    (g : upperUnipotent n E) :
    entrywiseCharacter ψ n (upperTwist σ hσ n g) = entrywiseCharacter ψ n g := by
  cases n with
  | zero => rfl
  | succ k =>
    apply Units.ext
    rw [entrywiseCharacter_apply_sum, entrywiseCharacter_apply_sum, upperTwist_sum, hψ]

theorem standardCharacter_trace_upperTwist [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [TopologicalSpace F] [TopologicalSpace E] [IsTopologicalRing F] [IsModuleTopology F E]
    (ψ : UnitaryAdditiveCharacter F) (g : upperUnipotent (n + 1) E) :
    standardCharacter ψ.tracePullback n (upperTwist σ hσ (n + 1) g) =
      standardCharacter ψ.tracePullback n g := by
  apply Units.ext
  rw [standardCharacter_apply, standardCharacter_apply, upperTwist_sum]
  change (ψ (Algebra.trace F E (σ _)) : ℂ) = (ψ (Algebra.trace F E _) : ℂ)
  rw [Algebra.trace_eq_of_algEquiv]

/-- The pinned simple-root homomorphisms are permuted by diagram reversal, with
coefficient conjugation on each parameter. -/
theorem upperTwist_adjacentUnit (i : Fin n) (x : E) :
    upperTwist σ hσ (n + 1) (adjacentUnit i x) = adjacentUnit i.rev (σ x) := by
  have hi : (adjacentUnit i x)⁻¹ = adjacentUnit i (-x) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← adjacentUnit_add, add_neg_cancel, adjacentUnit_zero]
  apply Subtype.ext
  apply Units.ext
  ext a b
  change glTwist σ (n + 1) hσ (adjacentUnit i x).val a b =
    Matrix.transvection i.rev.castSucc i.rev.succ (σ x) a b
  rw [glTwist_entry]
  change _ * σ (((adjacentUnit i x)⁻¹).val b.rev a.rev) = _
  rw [hi]
  change _ * σ (Matrix.transvection i.castSucc i.succ (-x) b.rev a.rev) = _
  have hb : i.castSucc = b.rev ↔ i.rev.succ = b := by
    rw [← Fin.rev_inj, Fin.rev_castSucc, Fin.rev_rev]
  have ha : i.succ = a.rev ↔ i.rev.castSucc = a := by
    rw [← Fin.rev_inj, Fin.rev_succ, Fin.rev_rev]
  simp only [transvection_apply, hb, ha, Fin.rev_inj, eq_comm (a := b) (b := a),
    and_comm (a := i.rev.succ = b) (b := i.rev.castSucc = a)]
  by_cases h : a = b
  · subst b
    have hn : ¬ (i.rev.castSucc = a ∧ i.rev.succ = a) := by
      rintro ⟨rfl, he⟩
      exact (ne_of_lt Fin.castSucc_lt_succ) he.symm
    simp [hn, sign_square]
  · simp only [h, ↓reduceIte, zero_add]
    split
    · next he =>
        obtain ⟨rfl, rfl⟩ := he
        rw [adjacent_sign, map_neg, neg_one_mul, neg_neg]
    · rw [map_zero, mul_zero]

end Langlands.Endoscopy
