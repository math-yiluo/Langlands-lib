import Langlands.Endoscopy.Tempered.SplitCentralizerProof
import Langlands.Endoscopy.Tempered.CyclicConjugacyStatement
import Langlands.Endoscopy.Classical.SplitBCParabolic
import Mathlib.Tactic.LinearCombination

/-! # Similitudes between cyclic infinitesimal isometries -/

noncomputable section
open scoped _root_.Matrix
namespace Langlands.Endoscopy.SplitBC
namespace CyclicConjugacy
variable {F : Type} [Field F] {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) F

open Polynomial in
private theorem approximation (F : Type) [Field F] [CharZero F] (k : ℕ) :
    ∃ p q : F[X], (1 + X) * p ^ 2 = 1 + X ^ (k+1) * q := by
  induction k with
  | zero => exact ⟨1, 1, by ring⟩
  | succ k ih =>
    obtain ⟨p,q,h⟩ := ih
    let z := X ^ (k+1) * q
    let t : F[X] := C ((2 : F)⁻¹)
    have ht : 2 * t = 1 := by
      simpa only [t, map_mul, map_ofNat, map_one] using congrArg (C : F → F[X]) (mul_inv_cancel₀ (two_ne_zero : (2 : F) ≠ 0))
    refine ⟨p * (1 - z * t), X ^ k * q ^ 2 * (t ^ 2 * (1 + z) - 1), ?_⟩
    rw [mul_pow, ← mul_assoc, h]
    dsimp only [z]
    linear_combination -(X ^ (k + 1) * q) * (1 + X ^ (k + 1) * q) * ht

private theorem root [CharZero F] (Q Y N : M) (hn : IsNilpotent N)
    (hs : Nᵀ * Q = Q * N) (hc : N * Y = Y * N) :
    ∃ R : M, Rᵀ * Q * (1 + N) * R = Q ∧ R * Y = Y * R := by
  obtain ⟨k,hk⟩ := hn
  obtain ⟨p,q,hp⟩ := approximation F k
  let R := Polynomial.aeval N p
  have he : (1 + N) * R ^ 2 = 1 := by
    simpa only [map_mul, map_pow, map_add, map_one, Polynomial.aeval_X, pow_succ N k, hk,
      zero_mul, add_zero] using congrArg (Polynomial.aeval N) hp
  have hp' : Rᵀ * Q = Q * R ∧ R * Y = Y * R ∧ R * N = N * R := by
    unfold R
    clear he hp
    induction p using Polynomial.induction_on' with
    | add p q ih jh =>
      simp only [map_add, Matrix.transpose_add, add_mul, mul_add, ih.1, ih.2.1, ih.2.2,
        jh.1, jh.2.1, jh.2.2, and_self]
    | monomial i a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      have hs' : (N ^ i)ᵀ * Q = Q * N ^ i := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [pow_succ, Matrix.transpose_mul, mul_assoc, ih, ← mul_assoc, hs,
            mul_assoc, ← pow_succ', ← pow_succ]
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hs',
        (show Commute N Y from hc).pow_left i |>.eq, (Commute.refl N).pow_left i |>.eq,
        and_self]
  refine ⟨R,?_,hp'.2.1⟩
  have hc' : R * (1 + N) = (1 + N) * R := by rw [mul_add,add_mul,one_mul,mul_one,hp'.2.2]
  rw [hp'.1, mul_assoc Q, hc', mul_assoc, mul_assoc, ← sq, he, mul_one]

private def frame (v : Fin d → F) (X : M) : M :=
  Matrix.of fun i j => ((X ^ j.val) *ᵥ v) i

private theorem cyclic {Y : M} (h : ∀ k : ℕ, Y ^ k = 0 ↔ d ≤ k) :
    ∃ v : Fin d → F, IsUnit (frame v Y) := by
  by_cases hd : d = 0
  · subst d
    exact ⟨0, (show frame 0 Y = 1 from Subsingleton.elim _ _) ▸ isUnit_one⟩
  have hh : Y ^ (d - 1) ≠ 0 := mt (h _).mp (by omega)
  obtain ⟨v,hv⟩ : ∃ v : Fin d → F, (Y ^ (d - 1)) *ᵥ v ≠ 0 := by
    by_contra! hz
    apply hh
    ext i j
    simpa using congrFun (hz (Pi.single j 1)) i
  refine ⟨v, Matrix.linearIndependent_col_iff_isUnit.mp ?_⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  change ∑ i : Fin d, c i • ((Y ^ i.val) *ᵥ v) = 0 at hc
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hh' := congrArg (fun z => (Y ^ (d - 1 - j.val)) *ᵥ z) hc
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add,
      Matrix.mulVec_zero] at hh'
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hh'
    · rw [show d - 1 - j.val + j.val = d - 1 by omega] at hh'
      exact (smul_eq_zero.mp hh').resolve_right hv
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hl|hl
      · rw [ih i hl, zero_smul]
      · rw [(h _).mpr (by omega), Matrix.zero_mulVec, smul_zero]

private theorem shift (v : Fin d → F) (X : M) (hx : X ^ d = 0) :
    X * frame v X = frame v X * Matrix.of (fun i j : Fin d =>
      if i.val = j.val + 1 then (1 : F) else 0) := by
  ext i j
  have hl : (X * frame v X) i j = ((X ^ (j.val + 1)) *ᵥ v) i := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rfl
  rw [hl, Matrix.mul_apply]
  by_cases hj : j.val + 1 < d
  · let k : Fin d := ⟨j.val + 1, hj⟩
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp [frame, k]
    · intro t _ ht
      simp [show t.val ≠ j.val + 1 from fun h => ht (Fin.ext h)]
  · have e : j.val + 1 = d := by omega
    simp [e, hx, fun t : Fin d => t.isLt.ne]

private theorem cyclic_conjugator {X Y : M} (hx : ∀ k : ℕ, X ^ k = 0 ↔ d ≤ k)
    (hy : ∀ k : ℕ, Y ^ k = 0 ↔ d ≤ k) : ∃ P : Mˣ, X * P.val = P.val * Y := by
  obtain ⟨v,u,hu⟩ := cyclic hx
  obtain ⟨w,t,ht⟩ := cyclic hy
  have e := shift w Y ((hy d).mpr le_rfl)
  have e' := shift v X ((hx d).mpr le_rfl)
  rw [← ht] at e
  rw [← hu] at e'
  refine ⟨u*t⁻¹, t.mul_left_inj.mp ?_⟩
  rw [Units.val_mul, mul_assoc, mul_assoc, Units.inv_mul, mul_one, mul_assoc, e,
    ← mul_assoc, mul_assoc u.val, Units.inv_mul, mul_one, e']

private theorem self_adjoint (Q : Mˣ) (P D : M) (h : Q.val * D = Pᵀ * Q.val * P)
    (hs : Q.valᵀ = Q.val ∨ Q.valᵀ = -Q.val) : Dᵀ * Q.val = Q.val * D := by
  have e := congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ← mul_assoc] at e
  rw [h]
  rcases hs with hs|hs
  · rwa [hs] at e
  · simpa only [hs, Matrix.mul_neg, Matrix.neg_mul, neg_inj] using e

private theorem commutes (Q : Mˣ) (P D X Y : M) (h : Q.val * D = Pᵀ * Q.val * P)
    (hx : Xᵀ * Q.val = -(Q.val * X)) (hy : Yᵀ * Q.val = -(Q.val * Y))
    (hp : X * P = P * Y) : D * Y = Y * D := by
  have ht := congrArg Matrix.transpose hp
  rw [Matrix.transpose_mul, Matrix.transpose_mul] at ht
  apply Q.mul_right_inj.mp
  rw [← mul_assoc, h, ← mul_assoc Q.val Y, ← neg_eq_iff_eq_neg.mpr hy,
    neg_mul, mul_assoc Yᵀ, h, ← mul_assoc, ← mul_assoc Yᵀ, ← ht, mul_assoc Pᵀ Xᵀ, hx]
  simp only [mul_assoc, neg_mul, mul_neg, neg_neg, hp]

private theorem central_scalar {D Y : M} (hd : 0 < d) (hs : Principal.Shift Y)
    (hy : Y ^ d = 0) (hc : D * Y = Y * D) (hu : IsUnit D) :
    ∃ a : F, a ≠ 0 ∧ IsNilpotent (D - a • (1 : M)) := by
  let z : Fin d := ⟨0,hd⟩
  obtain ⟨c,he⟩ := Principal.commute_poly hs D hc
  let U := Finset.univ.erase z
  let A := ∑ i ∈ U, c i • Y ^ (i.val - 1)
  have hA : A * Y = D - c z • (1 : M) := by
    rw [he, ← Finset.add_sum_erase _ _ (Finset.mem_univ z), show z.val = 0 from rfl,
      pow_zero, add_sub_cancel_left]
    unfold A
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hn : i.val ≠ 0 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
    rw [smul_mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hA' : Commute A Y := by
    change A * Y = Y * A
    unfold A
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_mul_assoc, mul_smul_comm, (Commute.refl Y).pow_left _ |>.eq]
  have hn : IsNilpotent (D - c z • (1 : M)) := hA ▸ hA'.isNilpotent_mul_left ⟨d,hy⟩
  refine ⟨c z, ?_, hn⟩
  intro h
  rw [h, zero_smul, sub_zero] at hn
  let _ : Nonempty (Fin d) := ⟨z⟩
  exact hn.not_isUnit hu

private theorem similitude [CharZero F] (Q : Mˣ) (X Y : M)
    (hs : Q.valᵀ = Q.val ∨ Q.valᵀ = -Q.val)
    (hx : Xᵀ * Q.val = -(Q.val * X)) (hy : Yᵀ * Q.val = -(Q.val * Y))
    (hY : Principal.Shift Y) (hx' : ∀ k : ℕ, X ^ k = 0 ↔ d ≤ k)
    (hy' : ∀ k : ℕ, Y ^ k = 0 ↔ d ≤ k) :
    ∃ (a : F) (S : M), a ≠ 0 ∧ Sᵀ * Q.val * S = a • Q.val ∧ X * S = S * Y := by
  by_cases hd : d = 0
  · subst d
    exact ⟨1,1,one_ne_zero,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  obtain ⟨P,hp⟩ := cyclic_conjugator hx' hy'
  let D := (Q⁻¹).val * (P.valᵀ * Q.val * P.val)
  have hu : IsUnit D := (Q⁻¹).isUnit.mul ((((Matrix.isUnit_transpose _).mpr P.isUnit).mul
    Q.isUnit).mul P.isUnit)
  have he : Q.val * D = P.valᵀ * Q.val * P.val := by rw [← mul_assoc, Units.mul_inv, one_mul]
  have hD := self_adjoint Q P.val D he hs
  have hD' := commutes Q P.val D X Y he hx hy hp
  obtain ⟨a,ha,hn⟩ := central_scalar (Nat.pos_of_ne_zero hd) hY ((hy' d).mpr le_rfl) hD' hu
  let N := a⁻¹ • (D - a • (1 : M))
  have hs' : Nᵀ * Q.val = Q.val * N := by
    simp only [N, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one, hD]
  have hc : N * Y = Y * N := by
    simp only [N, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one, hD']
  obtain ⟨R,hr,hr'⟩ := root Q.val Y N (hn.smul a⁻¹) hs' hc
  have hd' : D = a • (1 + N) := by rw [smul_add, smul_inv_smul₀ ha, add_sub_cancel]
  refine ⟨a,P.val * R,ha,?_,?_⟩
  · rw [Matrix.transpose_mul, mul_assoc, mul_assoc, ← mul_assoc P.valᵀ, ← mul_assoc _ P.val R, ← he, hd',
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, ← mul_assoc, ← mul_assoc, hr]
  · rw [← mul_assoc, hp, mul_assoc, mul_assoc, hr']

private theorem det_sq {Q S : M} {a : F} (hQ : IsUnit Q) (h : Sᵀ * Q * S = a • Q) :
    S.det ^ 2 = a ^ d := by
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] at hd
  apply ((Matrix.isUnit_iff_isUnit_det _).mp hQ).mul_left_inj.mp
  rw [← hd]
  ring

variable {b : Family} {n : ℕ}
open MulAction
attribute [local instance] adjointAction

private theorem gram_unit : IsUnit (gram b n F) := by
  rw [← coe_gramUnit]
  exact (gramUnit b n F).isUnit

private theorem symmetry (b : Family) (n : ℕ) :
    (gram b n F)ᵀ = gram b n F ∨ (gram b n F)ᵀ = -gram b n F := by
  cases b with
  | oddSO =>
    left
    ext i j
    simp [gram, show i = j.rev ↔ j = i.rev from Fin.rev_eq_iff.symm.trans eq_comm]
  | sp =>
    right
    ext i j
    by_cases h : j = i.rev
    · subst j
      have hi : n ≤ i.rev.val ↔ ¬ n ≤ i.val := by
        have hl : i.val < 2*n := i.isLt
        change n ≤ 2*n - (i.val + 1) ↔ ¬ n ≤ i.val
        omega
      simp only [Matrix.transpose_apply, gram, Matrix.of_apply, Fin.rev_rev, ite_true,
        Matrix.neg_apply, true_and, hi]
      by_cases hh : n ≤ i.val <;> simp [hh]
    · have hi : i ≠ j.rev := fun e => h (Fin.rev_eq_iff.mpr e).symm
      simp [gram, h, hi]

private theorem orbit_of_matrix {X Y : lieSpace b n F} (U : Mat b n F)
    (hi : Uᵀ * gram b n F * U = gram b n F) (hd : b = .oddSO → U.det = 1)
    (hc : X.val * U = U * Y.val) : X ∈ orbit (points b n F) Y := by
  have hu : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have he := det_sq gram_unit (hi.trans (one_smul F (gram b n F)).symm)
    rw [one_pow] at he
    exact isUnit_iff_ne_zero.mpr (fun h => by simp [h] at he)
  have hm : hu.unit ∈ points b n F := by
    rw [points, Subgroup.mem_inf, UnitaryGroup.mem_ofForm_iff, AlgHom.coe_id, Matrix.map_id]
    refine ⟨hi, ?_⟩
    split
    · apply MonoidHom.mem_ker.mpr
      exact Units.ext (hd ‹b = .oddSO›)
    · exact Subgroup.mem_top _
  refine ⟨⟨hu.unit,hm⟩, Subtype.ext ?_⟩
  change U * Y.val * (hu.unit⁻¹).val = X.val
  rw [← hc, mul_assoc, show U * (hu.unit⁻¹).val = 1 from hu.unit.mul_inv, mul_one]

private theorem odd_move {X Y : lieSpace .oddSO n F} {a : F} {S : Mat .oddSO n F}
    (ha : a ≠ 0) (hs : Sᵀ * gram .oddSO n F * S = a • gram .oddSO n F)
    (hc : X.val * S = S * Y.val) : X ∈ orbit (points .oddSO n F) Y := by
  have hdet : S.det ^ 2 = a ^ (2 * n + 1) := det_sq gram_unit hs
  let s := S.det / a ^ n
  have hs2 : s ^ 2 = a := by
    rw [div_pow, hdet, pow_succ, mul_comm 2 n, pow_mul]
    field_simp
  have hne : s ≠ 0 := by intro e; rw [e, zero_pow (by decide)] at hs2; exact ha hs2.symm
  have hd : s ^ (size .oddSO n) = S.det := by
    change s ^ (2 * n + 1) = S.det
    rw [pow_succ, pow_mul, hs2]
    exact mul_div_cancel₀ _ (pow_ne_zero _ ha)
  apply orbit_of_matrix (s⁻¹ • S)
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hs,
      smul_smul, ← sq, inv_pow, hs2, inv_smul_smul₀ ha]
  · intro _
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ← hd, inv_mul_cancel₀ (pow_ne_zero _ hne)]
  · rw [Matrix.smul_mul, Matrix.mul_smul, hc]

private def half (n : ℕ) (a : Fˣ) (i : Index .sp n) : F := if n ≤ i.val then (a : F) else 1

private def changeLast (n : ℕ) (a : Fˣ) : (Mat .sp n F)ˣ where
  val := Matrix.diagonal (half n a)
  inv := Matrix.diagonal (half n a⁻¹)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : n ≤ i.val <;> simp [half, hi]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : n ≤ i.val <;> simp [half, hi]

private theorem multiplier (n : ℕ) (a : Fˣ) :
    (changeLast n a).valᵀ * gram .sp n F * (changeLast n a).val = (a : F) • gram .sp n F := by
  ext i j
  rw [show (changeLast n a).val = Matrix.diagonal (half n a) from rfl, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul]
  by_cases he : j = i.rev
  · subst j
    have hi : n ≤ i.rev.val ↔ ¬ n ≤ i.val := by
      have hl : i.val < 2*n := i.isLt
      change n ≤ 2*n - (i.val + 1) ↔ ¬ n ≤ i.val
      omega
    simp only [half, hi]
    by_cases h : n ≤ i.val <;> simp [h, mul_comm]
  · simp [gram, he]

variable [CharZero F]

private theorem twist (c : Fin n → F) (a : Fˣ) :
    (principalRepresentative .sp c a).val * (changeLast n a).val =
      (changeLast n a).val * ∑ i : Fin n, c i • negativeSimple .sp F i := by
  change (∑ i : Fin n, principalWeight .sp c a i • negativeSimple .sp F i) * _ = _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ext i j
  rw [changeLast, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul]
  by_cases he : negativeSimple .sp F r i j = 0
  · simp [he]
  have hr : i.val = j.val + 1 ∧ (j.val = r.val ∨ i.rev.val = r.val) := by
    change negativeSimple .sp F r i j ≠ 0 at he
    rw [negativeSimple, Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff,
      Matrix.transpose_apply, rootVector, Matrix.sub_apply, Matrix.single_apply] at he
    have hi : i.val < 2*n := i.isLt
    have hj : j.val < 2*n := j.isLt
    rw [Fin.val_rev]
    change i.val = j.val + 1 ∧ (j.val = r.val ∨ 2*n - (i.val+1) = r.val)
    have h := he.2
    split at h
    · rename_i e
      simp only [Fin.ext_iff, row, nextCol] at e
      omega
    · split at h
      · exact (h (sub_self _)).elim
      · rw [Matrix.single_apply] at h
        split at h
        · rename_i e
          rw [Fin.ext_iff, Fin.ext_iff, Fin.val_rev, Fin.val_rev] at e
          simp only [row, nextCol, size] at e
          omega
        · exact (h (sub_self _)).elim
  rw [Fin.val_rev] at hr
  change i.val = j.val + 1 ∧ (j.val = r.val ∨ 2*n - (i.val+1) = r.val) at hr
  have hi : i.val < 2*n := i.isLt
  simp only [principalWeight, true_and, half]
  split_ifs <;> first | omega | ring

private theorem sp_move {c : Fin n → F} {a : Fˣ} {X : lieSpace .sp n F} {S : Mat .sp n F}
    (hs : Sᵀ * gram .sp n F * S = (a : F) • gram .sp n F)
    (hc : X.val * S = S * ∑ i : Fin n, c i • negativeSimple .sp F i) :
    X ∈ orbit (points .sp n F) (principalRepresentative .sp c a) := by
  let T := changeLast n a
  let U := S * (T⁻¹).val
  have he : U * T.val = S := by simp [U, mul_assoc]
  apply orbit_of_matrix U _ (by simp)
  · apply T.mul_left_inj.mp
    rw [mul_assoc, he, hc, mul_assoc, twist, ← mul_assoc, he]
  · apply T.mul_left_inj.mp
    apply ((Matrix.isUnit_transpose _).mpr T.isUnit).mul_right_inj.mp
    change T.valᵀ * (Uᵀ * gram .sp n F * U * T.val) = T.valᵀ * (gram .sp n F * T.val)
    rw [mul_assoc, he, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, he, hs,
      multiplier]

private theorem sp_of_square {a a' : Fˣ} (c : Fin n → F) (h : IsSquare (a / a')) :
    principalRepresentative .sp c a ∈ orbit (points .sp n F) (principalRepresentative .sp c a') := by
  obtain ⟨t,ht⟩ := h
  have e : (a : F) = (t : F) ^ 2 * (a' : F) := by
    rw [sq]
    exact congrArg Units.val (div_eq_iff_eq_mul.mp ht)
  apply sp_move (S := (t : F)⁻¹ • (changeLast n a).val)
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, multiplier,
      smul_smul, ← sq, inv_pow, smul_smul, e, inv_mul_cancel_left₀ (pow_ne_zero _ t.ne_zero)]
  · rw [Matrix.smul_mul, Matrix.mul_smul, twist]

omit [CharZero F] in
private theorem corner (hn : 0 < n) {Y A : Mat .sp n F} (hY : Principal.Shift Y)
    (hc : A * Y = Y * A) {a a' : Fˣ}
    (hA : (a' : F) • (Aᵀ * gram .sp n F * A) = (a : F) • gram .sp n F) : IsSquare (a / a') := by
  let z : Index .sp n := ⟨0, by change 0 < 2*n; omega⟩
  let l := z.rev
  have hl : l.val = 2*n - 1 := rfl
  have hz : z.val = 0 := rfl
  obtain ⟨u,hu⟩ := Principal.commute_poly hY A hc
  have diag (i : Index .sp n) : A i i = u z := by
    rw [hu, Matrix.sum_apply, Finset.sum_eq_single_of_mem z (Finset.mem_univ _), hz]
    · simp
    · intro j _ hj
      have hj' : j.val ≠ 0 := fun e => hj (Fin.ext e)
      have he : (Y ^ j.val) i i = 0 := by
        by_contra h
        have := (Principal.power hY _ _ _).mp h
        omega
      rw [Matrix.smul_apply, he, smul_zero]
  have last (i : Index .sp n) (hi : i ≠ l) : A i l = 0 := by
    rw [hu, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    have he : (Y ^ j.val) i l = 0 := by
      by_contra h
      have := (Principal.power hY _ _ _).mp h
      have hi' : i.val < 2*n := i.isLt
      exact hi (Fin.ext (by omega))
    rw [Matrix.smul_apply, he, smul_zero]
  have hg : gram .sp n F z l = 1 := by simp [gram, l, z, hn.ne']
  have e : (Aᵀ * gram .sp n F) z l = u z := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · rw [Matrix.transpose_apply, diag, hg, mul_one]
    · intro i _ hi
      have hi' : l ≠ i.rev := fun e => hi ((Fin.rev_injective e).symm)
      simp [gram,hi']
  have e' : (Aᵀ * gram .sp n F * A) z l = u z * u z := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · rw [e, diag]
    · intro i _ hi
      rw [last i hi, mul_zero]
  have eq := congrArg (fun B : Mat .sp n F => B z l) hA
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hg, e', mul_one,
    mul_comm (a' : F)] at eq
  have hnz : u z ≠ 0 := by
    intro h
    rw [h,zero_mul,zero_mul] at eq
    exact a.ne_zero eq.symm
  refine ⟨Units.mk0 (u z) hnz, div_eq_iff_eq_mul.mpr ?_⟩
  exact Units.ext eq.symm

omit [CharZero F] in
private theorem matrix_action {X Y : lieSpace b n F} {g : points b n F} (h : g • Y = X) :
    X.val * g.val.val = g.val.val * Y.val := by
  rw [← h]
  change g.val.val * Y.val * (g.val⁻¹).val * g.val.val = _
  rw [mul_assoc, Units.inv_mul, mul_one]

private theorem square_of_sp (hn : 0 < n) (c : Fin n → F) (hc : ∀ i, c i ≠ 0) {a a' : Fˣ}
    (h : principalRepresentative .sp c a ∈ orbit (points .sp n F) (principalRepresentative .sp c a')) :
    IsSquare (a / a') := by
  obtain ⟨g,hg⟩ := h
  let U := (g⁻¹).val.val
  let T := changeLast n a
  let T' := changeLast n a'
  let A := (T'⁻¹).val * (U * T.val)
  have he : T'.val * A = U * T.val := by simp [A, ← mul_assoc]
  have hi : Uᵀ * gram .sp n F * U = gram .sp n F := (g⁻¹).property.1
  have hu : (principalRepresentative .sp c a').val * U = U * (principalRepresentative .sp c a).val :=
    matrix_action (g := g⁻¹) (by rw [← hg, inv_smul_smul])
  apply corner hn (Principal.opposite_shift c hc) (A := A)
  · apply T'.mul_right_inj.mp
    rw [← mul_assoc, he, ← mul_assoc, ← twist c a', mul_assoc _ _ A, he,
      ← mul_assoc _ U T.val, hu, mul_assoc U _ T.val, twist, mul_assoc]
  · calc
      _ = Aᵀ * (T'.valᵀ * gram .sp n F * T'.val) * A := by
        rw [multiplier, Matrix.mul_smul, Matrix.smul_mul]
      _ = (T'.val * A)ᵀ * gram .sp n F * (T'.val * A) := by
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = T.valᵀ * (Uᵀ * gram .sp n F * U) * T.val := by
        rw [he]
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = _ := by rw [hi, multiplier]

omit [CharZero F] in
theorem weight_ne_zero (b : Family) (c : Fin n → F) (hc : ∀ i, c i ≠ 0) (a : Fˣ) (i : Fin n) :
    principalWeight b c a i ≠ 0 := by
  unfold principalWeight
  split
  · exact mul_ne_zero a.ne_zero (hc i)
  · exact hc i

theorem representative_power (b : Family) (c : Fin n → F) (hc : ∀ i, c i ≠ 0) (a : Fˣ) (k : ℕ) :
    (principalRepresentative b c a).val ^ k = 0 ↔ size b n ≤ k :=
  (splitCentralizer F b n (principalWeight b c a) (weight_ne_zero b c hc a)).2.1 k

omit [CharZero F] in
theorem power_eq_zero_iff {X Y : lieSpace b n F} (h : X ∈ orbit (points b n F) Y) (k : ℕ) :
    X.val ^ k = 0 ↔ Y.val ^ k = 0 := by
  obtain ⟨g,hg⟩ := h
  have hpow : X.val ^ k * g.val.val = g.val.val * Y.val ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, matrix_action hg, mul_assoc, ← pow_succ']
  rw [← g.val.mul_left_inj, hpow, zero_mul, ← mul_zero g.val.val, g.val.mul_right_inj, mul_zero]

private theorem exhaustion (c : Fin n → F) (hc : ∀ i, c i ≠ 0) {X : lieSpace b n F}
    (hx : ∀ k : ℕ, X.val ^ k = 0 ↔ size b n ≤ k) :
    ∃ a : Fˣ, X ∈ orbit (points b n F) (principalRepresentative b c a) := by
  let Y := principalRepresentative b c 1
  let Q : (Mat b n F)ˣ := gramUnit b n F
  have hQ : Q.val = gram b n F := coe_gramUnit
  have skew (Z : lieSpace b n F) : Z.valᵀ * Q.val = -(Q.val * Z.val) := by
    rw [hQ]
    exact eq_neg_of_add_eq_zero_left Z.property
  have hY : Principal.Shift Y.val := Principal.opposite_shift _ (weight_ne_zero b c hc 1)
  obtain ⟨a,S,ha,hs,h⟩ := similitude Q X.val Y.val (by rw [hQ]; exact symmetry b n)
    (skew X) (skew Y) hY hx (representative_power b c hc 1)
  rw [hQ] at hs
  cases b with
  | oddSO => exact ⟨1, odd_move ha hs h⟩
  | sp =>
    refine ⟨Units.mk0 a ha, sp_move (S := S) hs ?_⟩
    simpa [Y, principalRepresentative, principalWeight] using h

end CyclicConjugacy

open CyclicConjugacy MulAction
attribute [local instance] adjointAction

theorem cyclicConjugacy : CyclicConjugacyStatement := by
  intro F _ _ b n c hc
  constructor
  · intro X
    constructor
    · exact exhaustion c hc
    · rintro ⟨a,ha⟩ k
      exact (power_eq_zero_iff ha k).trans (representative_power b c hc a k)
  · intro a a'
    constructor
    · intro h
      cases b with
      | oddSO => exact Or.inl rfl
      | sp =>
        by_cases hn : n = 0
        · exact Or.inr (Or.inl hn)
        · exact Or.inr (Or.inr (square_of_sp (Nat.pos_of_ne_zero hn) c hc h))
    · rintro (rfl | rfl | h)
      · exact ⟨1, by simp [principalRepresentative, principalWeight]⟩
      · exact ⟨1, by simp [principalRepresentative]⟩
      · cases b with
        | oddSO => exact ⟨1, by simp [principalRepresentative, principalWeight]⟩
        | sp => exact sp_of_square c h

end Langlands.Endoscopy.SplitBC
