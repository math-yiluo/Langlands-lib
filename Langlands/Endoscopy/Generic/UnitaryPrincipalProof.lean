import Langlands.Endoscopy.Generic.UnitaryPrincipal
import Langlands.Endoscopy.Generic.RegularStringProof
import Langlands.Endoscopy.Generic.UnitaryRegularRankProof

/-! # Normalizing a cyclic unitary basis -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open UnitaryRegular Tempered.TraceCartan QuasiSplitUnitary Shimura.KottwitzDual
open scoped _root_.Matrix
namespace UnitaryPrincipal
variable {E : Type} [Field E] {n : ℕ}

private def frame (X : Matrix (Fin (n+1)) (Fin (n+1)) E) (v : Fin (n+1) → E) :
    Matrix (Fin (n+1)) (Fin (n+1)) E := Matrix.of fun i j => (X ^ j.val *ᵥ v) i

private theorem shift (X : Matrix (Fin (n+1)) (Fin (n+1)) E) (v : Fin (n+1) → E)
    (hx : X ^ (n+1) = 0) (s : Fin (n+1) → E) (hs : ∀ i, s i ≠ 0) :
    ∃ t : Fin n → E, (∀ i, t i ≠ 0) ∧
      X * (frame X v * Matrix.diagonal s) = frame X v * Matrix.diagonal s * (upper t)ᵀ := by
  let t (i : Fin n) := s i.castSucc / s i.succ
  refine ⟨t, fun i => div_ne_zero (hs _) (hs _), ?_⟩
  have h (i j : Fin (n+1)) : (X * frame X v) i j = (X ^ (j.val+1) *ᵥ v) i := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rfl
  have hu (i j : Fin n) : upper t i.castSucc j.succ = if i = j then t i else 0 := by
    simp [upper, Matrix.sum_apply, Matrix.single_apply, ite_and, eq_comm]
  rw [← mul_assoc]
  ext i j : 1
  rw [Matrix.mul_diagonal,h,Matrix.mul_apply]
  cases j using Fin.lastCases with
  | last => simp [hx,upper,Matrix.sum_apply]
  | cast j =>
    rw [Finset.sum_eq_single_of_mem j.succ (Finset.mem_univ _)]
    · rw [Matrix.transpose_apply,hu,ite_eq_left rfl,Matrix.mul_diagonal, mul_assoc]
      unfold t
      rw [mul_div_cancel₀ _ (hs _)]
      rfl
    · intro k _ hk
      cases k using Fin.cases with
      | zero => simp [upper,Matrix.sum_apply]
      | succ k => simp [hu, show j ≠ k by intro e; exact hk (congrArg Fin.succ e.symm)]

variable [StarRing E]

private theorem gram (X : Matrix (Fin (n+1)) (Fin (n+1)) E) (v : Fin (n+1) → E) (c : E)
    (h : ∀ i j : ℕ, (starRingEnd E ∘ (X ^ i *ᵥ v)) ⬝ᵥ signedAntidiagonal (n+1) E *ᵥ (X ^ j *ᵥ v) =
      if i+j = n then (-1) ^ i * c else 0) :
    (frame X v)ᴴ * signedAntidiagonal (n+1) E * frame X v = c • signedAntidiagonal (n+1) E := by
  rw [mul_assoc]
  ext i j : 1
  change (starRingEnd E ∘ (X ^ i.val *ᵥ v)) ⬝ᵥ signedAntidiagonal (n+1) E *ᵥ (X ^ j.val *ᵥ v) = _
  have hi : i.val + j.val = n ↔ j = i.rev := by rw [Fin.ext_iff,Fin.val_rev]; omega
  rw [h,Matrix.smul_apply]
  simp [hi,signedAntidiagonal,smul_eq_mul,mul_comm]

private theorem fixed (P : Matrix (Fin (n+1)) (Fin (n+1)) E) (c : E)
    (hs : (signedAntidiagonal (n+1) E)ᴴ = signedAntidiagonal (n+1) E ∨
      (signedAntidiagonal (n+1) E)ᴴ = -signedAntidiagonal (n+1) E)
    (h : Pᴴ * signedAntidiagonal (n+1) E * P = c • signedAntidiagonal (n+1) E) : star c = c := by
  let J := signedAntidiagonal (n+1) E
  have ht : Pᴴ * Jᴴ * P = star c • Jᴴ := by
    have ht := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← mul_assoc, Matrix.conjTranspose_smul] at ht
    exact ht
  have he : c • J = star c • J := by
    change Jᴴ = J ∨ Jᴴ = -J at hs
    rcases hs with hs|hs
    · rw [hs] at ht
      exact h.symm.trans ht
    · rw [hs,mul_neg,neg_mul,smul_neg,neg_inj] at ht
      exact h.symm.trans ht
  have he' := Matrix.ext_iff.mpr he 0 (Fin.rev 0)
  simpa [J,signedAntidiagonal] using he'.symm

private theorem scales (P : Matrix (Fin (n+1)) (Fin (n+1)) E) (c : E) (hc : c ≠ 0)
    (hf : star c = c)
    (h : Pᴴ * signedAntidiagonal (n+1) E * P = c • signedAntidiagonal (n+1) E) :
    ∃ s : Fin (n+1) → E, (∀ i, s i ≠ 0) ∧ ∀ i, star (s i) * c * s i.rev = 1 := by
  have hj := ((Matrix.isUnit_iff_isUnit_det _).mp (signedAntidiagonalUnit (n+1) E).isUnit).ne_zero
  have hd : star P.det * P.det = c ^ (n+1) := by
    apply mul_right_cancel₀ hj
    have he := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul,
      Fintype.card_fin, mul_right_comm] at he
    exact he
  have hp : P.det ≠ 0 := fun hz => (pow_ne_zero (n+1) hc) (hd.symm.trans (by rw [hz,mul_zero]))
  let s (i : Fin (n+1)) := if 2*i.val < n then (1 : E) else if n < 2*i.val then c⁻¹ else
    c ^ i.val / P.det
  refine ⟨s,fun i => ?_,fun i => ?_⟩
  · unfold s
    split_ifs
    · exact one_ne_zero
    · exact inv_ne_zero hc
    · exact div_ne_zero (pow_ne_zero _ hc) hp
  have hv := Fin.val_rev i
  rcases lt_trichotomy (2*i.val) n with hl|he|hg
  · simp only [s,hl,show ¬ 2*i.rev.val < n by omega,show n < 2*i.rev.val by omega,↓reduceIte]
    simp [hc]
  · have hr : i.rev = i := Fin.ext (by omega)
    rw [hr]
    simp only [s, he, lt_self_iff_false, ↓reduceIte, star_div₀, star_pow, hf]
    field_simp
    rw [div_eq_iff (show star P.det ≠ 0 by simpa using hp), mul_comm P.det, hd,
      ← pow_mul, mul_comm i.val, he, pow_succ]
  · simp only [s,hg,show ¬ 2*i.val < n by omega,show 2*i.rev.val < n by omega,↓reduceIte]
    simp [hf,hc]

private theorem normalize (P : Matrix (Fin (n+1)) (Fin (n+1)) E) (c : E)
    (h : Pᴴ * signedAntidiagonal (n+1) E * P = c • signedAntidiagonal (n+1) E)
    (s : Fin (n+1) → E) (hs : ∀ i, star (s i) * c * s i.rev = 1) :
    let Q := P * Matrix.diagonal s
    Qᴴ * signedAntidiagonal (n+1) E * Q = signedAntidiagonal (n+1) E := by
  dsimp only
  rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, mul_assoc _ Pᴴ,
    ← mul_assoc, mul_assoc _ (Pᴴ * _), h]
  ext i j : 1
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Pi.star_apply]
  by_cases hj : j = i.rev
  · subst j
    simp only [signedAntidiagonal, ↓reduceIte]
    linear_combination (-1 : E) ^ i.val * hs i
  · simp [signedAntidiagonal,hj]

end UnitaryPrincipal
open UnitaryPrincipal UnitaryLowerRank

theorem unitaryPrincipal : UnitaryPrincipalStatement := by
  intro F _ _ a _ n x hx hn
  obtain ⟨H,L,hH,_,_,h₁,h₂,h₃⟩ := triple a (n+1) x hx
  have he := NilpotentString.power hx
  rw [Fintype.card_fin] at he
  obtain ⟨v,c,hc,h⟩ := regularString (starRingEnd (Extension a)) (J a (n+1)) x.val H L n
    (Or.inl (Fintype.card_fin _)) (gram_unit a _) x.property hH he hn h₁
    (by rw [two_smul] at h₂ ⊢; exact h₂) (by rw [two_smul] at h₃ ⊢; exact h₃)
  let P := frame x.val v
  have hg := gram x.val v c h
  have hf := fixed P c (gram_sign a _) hg
  obtain ⟨s,hs,hs'⟩ := scales P c hc hf hg
  let Q := P * Matrix.diagonal s
  have hq : Qᴴ * J a (n+1) * Q = J a (n+1) := normalize P c hg s hs'
  have hu : IsUnit Q := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hz
    have hz' := congrArg Matrix.det hq
    rw [Matrix.det_mul,hz,mul_zero] at hz'
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (gram_unit a _)).ne_zero hz'.symm
  let g : groupOf (conjugation a) (n+1) := ⟨hu.unit,(unitary_mem a _ _).mpr hq⟩
  obtain ⟨t,ht,ht'⟩ := shift x.val v he s hs
  refine ⟨g,t,ht,?_⟩
  change (hu.unit⁻¹).val * x.val * Q = _
  rw [mul_assoc,show x.val * Q = Q * (upper t)ᵀ from ht', ← mul_assoc]
  change (hu.unit⁻¹).val * hu.unit.val * _ = _
  rw [Units.inv_mul,one_mul]

end Langlands.Endoscopy.Generic
