import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointModel
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTits
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightPathProof
import Langlands.Endoscopy.Classical.TitsEvenActionMatrix
import Langlands.Endoscopy.Classical.TitsEvenExtendedProof
import Langlands.Endoscopy.Classical.TitsEvenEpsilonProof

/-! # The dual Tits representative and the diagram action -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint

open ClassicalTits ClassicalWeight ClassicalForm OppositeRoot SelfDualBlocks
open BC.Transporter (scalar perm)
open scoped _root_.Matrix Classical

variable {k : Kind} {n : ℕ} {L M : Levi k n} {a : Signed n}

/-- Row occupied by a given column in the defining representation of the dual group. -/
def dualPerm (k : Kind) (a : Signed n) : Equiv.Perm (Fin (size k n)) :=
  match k with
  | .linear => a.perm
  | .odd => perm (k := .symplectic) (by decide) a
  | .symplectic => perm (k := .odd) (by decide) a
  | .even => perm (k := .even) (by decide) a

/-- The pinned lift in the dual kind, including the full orthogonal component. -/
def dualLift (k : Kind) (a : Signed n) : GL (Fin (size k n)) ℂ :=
  monomial (dualPerm k a) (scalar ℂ k.dual a)

theorem dualPerm_apply (ha : a.valid k) (i : Fin (size k n)) :
    dualPerm k a i = row k.dual a i := by
  cases k with
  | linear =>
    change Fin n at i
    change a.perm i = row .linear a i
    simp [row, left, Kind.dim, ha rfl, i.isLt]
  | _ => rfl

theorem dualLift_val (ha : a.valid k) : (dualLift k a).val = matrix k.dual ℂ a := by
  ext i j
  rw [dualLift, monomial_apply, matrix, dualPerm_apply ha]
  simp only [eq_comm (a := i)]
  rfl

theorem dualLift_pinned (ha : a.valid k) :
    Pinned (k := k.dual) a (dualLift k a).val := by
  apply pinned_of_eq _ (dualLift_val ha)
  cases k <;> first | exact ha | exact fun e => by cases e

theorem dualLift_isometry (k : Kind) (a : Signed n) (hk : k ≠ .linear) :
    (dualLift k a).valᵀ * gram k n * (dualLift k a).val = gram k n := by
  cases k with
  | linear => exact (hk rfl).elim
  | odd =>
    simp only [gram, true_and]
    refine monomial_transpose_mul_mul (dualPerm .odd a) (scalar ℂ .symplectic a)
      (fun i => if n ≤ i.val then -1 else 1) (BC.Transporter.rev_perm .sp a) (fun i => ?_)
    simpa only [BC.Transporter.gramEntry, true_and] using!
      BC.Transporter.paired_coeff ℂ .sp a i
  | symplectic =>
    simp only [gram, reduceCtorEq, false_and, ↓reduceIte]
    refine monomial_transpose_mul_mul (dualPerm .symplectic a) (scalar ℂ .odd a)
      (fun _ => 1) (BC.Transporter.rev_perm .oddSO a) (fun i => ?_)
    simpa only [BC.Transporter.gramEntry, reduceCtorEq, false_and, ↓reduceIte] using!
      BC.Transporter.paired_coeff ℂ .oddSO a i
  | even =>
    simp only [gram, reduceCtorEq, false_and, ↓reduceIte]
    exact monomial_transpose_mul_mul (Even.Chart.P a) (scalar ℂ .even a) (fun _ => 1)
      (BC.Transporter.rev_perm .sp a) (fun i => (mul_one _).trans (Even.Chart.paired ℂ a i))

theorem dualLift_even_det (a : Signed n) :
    (dualLift .even a).val.det = (-1 : ℂ) ^ a.flips.card := by
  rw [neg_one_pow_eq_parSign]
  exact Even.Chart.det_mono ℂ a

theorem dualLift_odd_det (a : Signed n) : (dualLift .odd a).val.det = 1 := by
  have hp : Equiv.Perm.sign (dualPerm .odd a) = (-1) ^ a.flips.card := by
    have he : dualPerm .odd a = Even.Chart.P a := by ext i; rfl
    rw [he]
    exact Even.Chart.sign_perm a
  rw [dualLift, det_monomial, hp]
  change (↑(↑((-1 : ℤˣ) ^ a.flips.card) : ℤ) : ℂ) * (∏ i, coeff .symplectic ℂ a i) = 1
  have h : ∏ i, coeff .symplectic ℂ a i = (-1 : ℂ) ^ a.flips.card := by
    change (∏ i : Even.Chart.I n, coeff .symplectic ℂ a i) = _
    rw [← Equiv.prod_comp (Even.Chart.sides n) (fun i => coeff .symplectic ℂ a i),
      Fintype.prod_prod_type]
    have he (i : Fin n) : (∏ t : Bool, coeff .symplectic ℂ a (Even.Chart.sides n (i, t))) =
        if a.flip i then -1 else 1 := by
      rw [Fintype.prod_bool]
      change coeff .symplectic ℂ a (left .symplectic i).rev *
        coeff .symplectic ℂ a (left .symplectic i) = _
      rw [coeff_rev_left _ _ (by decide), coeff_left, mul_assoc,
        inv_mul_cancel₀ (BC.Transporter.leading_ne ℂ a i), mul_one]
      simp only [true_and]
    simp only [he, ← Finset.prod_filter, Finset.prod_const, Signed.flips]
  rw [h]
  push_cast
  rw [← mul_pow]
  simp

/-- The representative belongs to the connected dual group exactly when the
orthogonal component bit is trivial. -/
theorem dualLift_mem_iff (k : Kind) (a : Signed n) :
    dualLift k a ∈ group k n ↔ ¬ outside k a := by
  constructor
  · intro h ho
    obtain ⟨rfl, he⟩ := ho
    have hd := (h (by decide)).2
    rw [dualLift_even_det, neg_one_pow_eq_parSign, parSign, ZMod.val_natCast, he] at hd
    norm_num at hd
  · intro h hk
    refine ⟨dualLift_isometry k a hk, ?_⟩
    cases k with
    | linear => exact (hk rfl).elim
    | odd => exact dualLift_odd_det a
    | symplectic => exact BC.Transporter.det_odd ℂ a
    | even =>
      have he : a.flips.card % 2 ≠ 1 := fun e => h ⟨rfl, e⟩
      rw [dualLift_even_det, neg_one_pow_eq_parSign, parSign, ZMod.val_natCast,
        show a.flips.card % 2 = 0 by omega, pow_zero]

theorem weight_dualPerm (ha : a.valid k) (i : Fin (size k n)) :
    weight k n (dualPerm k a i) = a.act (weight k n i) := by
  rw [dualPerm_apply ha]
  have hw (j : Fin n) : weight k n (left k.dual j) = axis j := weight_of_lt j.isLt
  have hn (h : k.dual ≠ .linear) : k ≠ .linear := fun e => h (by rw [e]; rfl)
  rcases coord_cases k.dual i with ⟨j, rfl⟩ | ⟨h, j, rfl⟩ | ⟨hi, hi'⟩
  · rw [row_left, hw, Coroot.act_axis]
    split
    · have h : k ≠ .linear := fun e => by simp_all [ha e]
      rw [weight_rev h, hw]
    · exact hw _
  · rw [row_rev_left _ h, weight_rev (hn h), hw, map_neg, Coroot.act_axis]
    split <;> simp only [weight_rev (hn h), hw, neg_neg]
  · rw [row_middle _ _ _ hi hi', weight_of_not_lt hi hi', map_zero]

open EvenOrthogonal.MatrixModel (swapMatrix mid mid')

theorem dualLift_swapLast (n : ℕ) : dualLift .even (swapLast n) =
    (middleUnit : GL (Fin (size .even n)) ℂ) := by
  apply Units.ext
  rw [dualLift_val (fun e => by cases e)]
  cases n with
  | zero => exact Matrix.ext fun i => Fin.elim0 i
  | succ m =>
    change matrix .even ℂ (swapLast (m+1)) = _
    rw [Even.matrix_swapLast, Even.componentMatrix_swapLast]
    have he : middle .even (m+1) = Equiv.swap (mid m) (mid' m) := by
      unfold middle
      split
      · rfl
      · simp [size, Kind.dual, Kind.dim] at *
    ext i j
    change (swapMatrix m : GL (Fin (size .even (m+1))) ℂ).val i j =
      (middle .even (m+1)).toPEquiv.toMatrix i j
    rw [swapMatrix, monomial_apply, he]
    change EvenOrthogonal.MatrixModel.Coord m at i j
    change _ = ((Equiv.swap (mid m) (mid' m)).toPEquiv.toMatrix i j : ℂ)
    rw [PEquiv.toMatrix_apply]
    simp [Equiv.swap_apply_eq_iff]

theorem dualLift_commutes (ha : ∀ i : Fin n, i.val + 1 = n → a.perm i = i) :
    dualLift .even a * middleUnit = middleUnit * dualLift .even a := by
  rw [← dualLift_swapLast]
  apply Units.ext
  simp only [Units.val_mul, dualLift_val (k := .even) (a := a) (fun e => by cases e),
    dualLift_val (k := .even) (a := swapLast n) (fun e => by cases e)]
  exact Even.Extended.matrix_commutes ℂ a ha

private theorem perm_last {L M : Levi .even n} (hL : Twist.orthogonal.Fits L)
    (hM : Twist.orthogonal.Fits M) (ha : L.Relative M a) (i : Fin n) (hi : i.val + 1 = n) :
    a.perm i = i := by
  have e := congrFun (ha.2.1 (fun _ => 1)) (a.perm i)
  rw [hM.2] at e
  by_cases h : (a.perm i).val + 1 = n
  · exact Fin.ext (by omega)
  · have he : L.galois.act (fun _ => 1) i = -1 := by simp only [hL.2, hi, ↓reduceIte]
    generalize L.galois.act (fun _ => 1) = y at e he
    cases hf : a.flip i <;> simp [Signed.act, he, hf, h] at e

private theorem perm_rev {L M : Levi .linear n} (hL : Twist.unitary.Fits L)
    (hM : Twist.unitary.Fits M) (ha : L.Relative M a) (i : Fin n) :
    a.perm i.rev = (a.perm i).rev := by
  have act (x : Lattice n) (j : Fin n) : a.act x (a.perm j) = x j := by
    simp [Signed.act, ha.1 rfl]
  let x : Lattice n := fun j => j.val
  have e := congrFun (ha.2.1 x) (a.perm i)
  rw [act, hL.2, hM.2, neg_inj] at e
  obtain ⟨j, hj⟩ := a.perm.surjective (a.perm i).rev
  rw [← hj, act] at e
  rw [show i.rev = j from Fin.ext (Int.ofNat_inj.mp e), hj]

open Langlands.Shimura
open NormalizedIntertwining.Archimedean (titsLift)

private theorem unitary_preserves (ha : a.valid .linear)
    (hr : ∀ i, a.perm i.rev = (a.perm i).rev) :
    let U : GL (Fin n) ℂ := dualLift .linear a
    U.valᵀ * unitaryGram n * U.val =
      unitaryGram n := by
  intro U
  have he : U = titsLift ℂ a.perm :=
    Units.ext ((dualLift_val ha).trans (linearTits_pinned ℂ ha).1.symm)
  rw [he]
  have h := unitaryTits_mem hr
  rw [QuasiSplitUnitary.mem_groupOf_iff_conjTranspose Complex.conjAe
    (by ext z; exact star_star z)] at h
  have ht : (titsLift ℂ a.perm).valᴴ = (titsLift ℂ a.perm).valᵀ := by
    rw [linearTits_eq]
    ext i j
    by_cases h : j = a.perm i <;>
      simp [Matrix.conjTranspose_apply, monomial_apply, linearSigns, h]
  rw [← ht]
  exact h

/-- The dual representative is rational for the specified diagram action. -/
theorem dualLift_fixed {t : Twist} (hL : t.Fits L) (hM : t.Fits M) (ha : L.Relative M a) :
    twistUnit t (dualLift k a) = dualLift k a := by
  apply Units.ext
  rw [twistUnit_val]
  cases t with
  | split => rfl
  | orthogonal =>
    obtain rfl : k = .even := hL.1
    rw [twistGroup, submatrix_middle]
    change (middleUnit * dualLift .even a * middleUnit⁻¹ :
      GL (Fin (size .even n)) ℂ).val = _
    rw [← dualLift_commutes (perm_last hL hM ha), mul_inv_cancel_right]
  | unitary =>
    obtain rfl : k = .linear := hL.1
    let U : GL (Fin n) ℂ := dualLift .linear a
    have hi : U.valᵀ * unitaryGram n * U.val = unitaryGram n :=
      unitary_preserves ha.1 (perm_rev hL hM ha)
    have e : (U⁻¹).valᵀ * unitaryGram n = unitaryGram n * U.val := by
      calc _ = (U⁻¹).valᵀ * (U.valᵀ * unitaryGram n * U.val) := by rw [hi]
           _ = (U.val * (U⁻¹).val)ᵀ * unitaryGram n * U.val := by
             simp only [Matrix.transpose_mul, Matrix.mul_assoc]
           _ = _ := by rw [Units.mul_inv, Matrix.transpose_one, Matrix.one_mul]
    change unitaryGram n * (U⁻¹).valᵀ * unitaryGramInv n = U.val
    calc _ = unitaryGramInv n * ((U⁻¹).valᵀ * unitaryGram n) := by
               simp only [unitaryGramInv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
         _ = _ := by rw [e, ← Matrix.mul_assoc, unitaryGram_inv_mul, Matrix.one_mul]

end Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint
