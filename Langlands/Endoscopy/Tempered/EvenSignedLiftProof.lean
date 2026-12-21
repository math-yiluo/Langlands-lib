import Langlands.Endoscopy.Tempered.EvenSignedLiftStatement
import Langlands.Endoscopy.Tempered.SplitBCSignedLiftProof

/-! # Signed block permutations in even special orthogonal groups -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open GenericIntertwining EvenOrthogonal
open scoped _root_.Matrix Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u

namespace EvenSignedLift

open SplitBC.LeviBlocks SplitBCSignedLift

variable {n : ℕ} {c : Cuts n} (D : SignedBlocks c.width)

abbrev Pair (c : Cuts n) := Cell c ⊕ Cell c

/-! ## The sign of the permutation on the paired cells -/

def sgn (t : ZMod 2) : ℤˣ := if t = 0 then 1 else -1

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  revert a b
  decide

theorem sgn_sum {α : Type} (s : Finset α) (f : α → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

def sides (c : Cuts n) : Pair c ≃ Cell c × Bool where
  toFun := Sum.elim (fun i => (i, true)) (fun i => (i, false))
  invFun := fun (i,b) => if b then .inl i else .inr i
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨i,_|_⟩ <;> rfl

def turn (i : Cell c) : Equiv.Perm Bool :=
  if D.sign i.1 = 0 then 1 else Equiv.swap true false

def exchange : Equiv.Perm (Pair c) :=
  (sides c).symm.permCongr (Equiv.prodCongrRight (turn D))

theorem sign_exchange : Equiv.Perm.sign (exchange D) = sgn D.parity := by
  rw [exchange, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight]
  have h (i : Cell c) : Equiv.Perm.sign (turn D i) = sgn (D.sign i.1) := by
    unfold turn sgn
    split_ifs
    · exact map_one _
    · exact Equiv.Perm.sign_swap (by decide)
  simp_rw [h]
  rw [← sgn_sum, Fintype.sum_sigma, SignedBlocks.parity]
  simp [mul_comm]

def reverseCell : Cell c → Cell c
  | ⟨k,i⟩ => if D.sign k = 0 then ⟨k,i⟩ else ⟨k,i.rev⟩

theorem reverse_twice : Function.Involutive (reverseCell D) := by
  rintro ⟨k,i⟩
  have hr (j : Fin (c.width k)) : reverseCell D ⟨k,j⟩ =
      if D.sign k = 0 then ⟨k,j⟩ else ⟨k,j.rev⟩ := rfl
  rw [hr i]
  split_ifs with h
  · rw [hr, ite_eq_left h]
  · rw [hr, ite_eq_right h, Fin.rev_rev]

def move : Equiv.Perm (Cell c) := (reverse_twice D).toPerm.trans (cellPerm D)

def rearrange : Equiv.Perm (Pair c) := (Equiv.sumCongr (move D) (move D)) * exchange D

theorem sign_rearrange : Equiv.Perm.sign (rearrange D) = sgn D.parity := by
  rw [rearrange, Equiv.Perm.sign_mul, Equiv.Perm.sign_sumCongr, Int.units_mul_self, one_mul,
    sign_exchange]

theorem rearrange_left (k : c.ends) (i : Fin (c.width k)) :
    rearrange D (.inl ⟨k,i⟩) = if D.sign k = 0 then .inl (cellPerm D ⟨k,i⟩)
      else .inr (cellPerm D ⟨k,i.rev⟩) := by
  by_cases h : D.sign k = 0 <;>
    simp [rearrange, exchange, sides, Equiv.prodCongrRight, turn, move, reverseCell, h]

theorem rearrange_right (k : c.ends) (i : Fin (c.width k)) :
    rearrange D (.inr ⟨k,i⟩) = if D.sign k = 0 then .inr (cellPerm D ⟨k,i⟩)
      else .inl (cellPerm D ⟨k,i.rev⟩) := by
  by_cases h : D.sign k = 0 <;>
    simp [rearrange, exchange, sides, Equiv.prodCongrRight, turn, move, reverseCell, h]

theorem rearrange_swap (i : Pair c) : rearrange D i.swap = (rearrange D i).swap := by
  rcases i with ⟨k,i⟩|⟨k,i⟩ <;> by_cases h : D.sign k = 0 <;>
    simp [rearrange_left, rearrange_right, h]

/-! ## The monomial matrix, in the direction from output to input -/

variable (F : Type u) [Field F]

def incl : Pair c → Coord .oddSO c := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)

def weight (i : Pair c) : F := coeff D .oddSO F (incl i)

theorem weight_swap (i : Pair c) : weight D F i.swap = weight D F i := by
  rcases i with ⟨k,i⟩|⟨k,i⟩ <;> simp [weight, incl, coeff, formSign]

theorem weight_sq (i : Pair c) : weight D F i * weight D F i = 1 := by
  suffices h : ∀ k (j : Fin (c.width k)),
      weight D F (.inl ⟨k,j⟩) * weight D F (.inl ⟨k,j⟩) = 1 by
    rcases i with ⟨k,j⟩|⟨k,j⟩
    · exact h k j
    · rw [← weight_swap, Sum.swap_inr]; exact h k j
  intro k j
  by_cases he : D.sign k = 0
  · simp [weight, incl, coeff, he]
  · simp [weight, incl, coeff, he, ← mul_pow]

def V : Matrix (Pair c) (Pair c) F :=
  Matrix.of fun i j => if i = rearrange D j then weight D F j else 0

theorem V_swap (i j : Pair c) : V D F i.swap j.swap = V D F i j := by
  have hs : Function.Injective (Sum.swap : Pair c → Pair c) :=
    (Equiv.sumComm _ _).injective
  simp only [V, Matrix.of_apply, rearrange_swap, weight_swap, hs.eq_iff]

theorem V_orthogonal : (V D F)ᵀ * V D F = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single (rearrange D i)]
  · by_cases h : i = j
    · subst j; simp [V, weight_sq]
    · simp [V, h]
  · intro k hk
    simp [V, hk]

theorem V_det : (V D F).det = if D.parity = 0 then 1 else -1 := by
  have hm : V D F = (rearrange D)⁻¹.permMatrix F * Matrix.diagonal (weight D F) := by
    ext i j
    rw [V, Matrix.of_apply, Matrix.mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.Perm.inv_def]
    by_cases h : i = rearrange D j
    · subst i; simp
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [← h', Equiv.apply_symm_apply])), zero_mul]
  have hp : (∏ i, weight D F i) = 1 := by
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [← weight_swap D F (.inr i), Sum.swap_inr, weight_sq]
  rw [hm, Matrix.det_mul, Matrix.det_permutation, Matrix.det_diagonal, hp, mul_one,
    Equiv.Perm.sign_inv, sign_rearrange, sgn]
  split_ifs <;> simp

variable {F}

def diag (a : c.Blocks F) : Matrix (Pair c) (Pair c) F :=
  Matrix.fromBlocks (cellMatrix c a) 0 0 (cellMatrix c a⁻¹)ᵀ

theorem incl_rearrange (i : Pair c) : incl (rearrange D i) = rho D .oddSO (incl i) := by
  rcases i with ⟨k,i⟩|⟨k,i⟩ <;> by_cases h : D.sign k = 0 <;>
    simp [incl, rearrange_left, rearrange_right, h, rho_inl, rho_inr, cellPerm_apply]

theorem diag_incl (a : c.Blocks F) (i j : Pair c) :
    coordMatrix .oddSO c a 1 (incl i) (incl j) = diag a i j := by
  cases i <;> cases j <;> rfl

theorem intertwine (a : c.Blocks F) : diag a * V D F = V D F * diag (D.act a) := by
  ext x j
  obtain ⟨i, rfl⟩ := (rearrange D).surjective x
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_eq_single (rearrange D j),
    Fintype.sum_eq_single i]
  · have h := coord_rho D .oddSO a 1 (incl i) (incl j)
    rw [← incl_rearrange, ← incl_rearrange, diag_incl, diag_incl] at h
    simpa only [V, Matrix.of_apply, ite_true, weight] using h
  · intro k hk
    simp [V, Ne.symm hk]
  · intro k hk
    simp [V, hk]

/-! ## The full orthogonal representative on either split wing -/

section Wings

open EpsilonHermitianForm

variable {m : ℕ} {d : Fˣ} (c : Cuts m) (r : {r : F // r ^ 2 = d.val})
  [CharZero F] (D : SignedBlocks c.finish.width)

def wingRep : full m d :=
  ofLinearMap (form_nondegenerate m d) (Matrix.toLin (Wing.basis c r) (Wing.basis c r) (V D F)) (by
    let f := Matrix.toLin (Wing.basis c r) (Wing.basis c r)
    have h : ∀ x y, form m d (f (V D F) x) y = form m d x (f (V D F)ᵀ y) := by
      apply (Wing.adjoint c r _ _).mp
      intro i j
      simp only [Wing.mat, f, LinearMap.toMatrix_toLin, Matrix.transpose_apply]
      exact (V_swap D F i j).symm
    intro x y
    rw [h, ← LinearMap.comp_apply]
    change form m d x (((Matrix.toLin _ _ _).comp (Matrix.toLin _ _ _)) y) = _
    rw [← Matrix.toLin_mul, V_orthogonal, Matrix.toLin_one, LinearMap.id_apply])

theorem wingRep_matrix : Wing.rep c r (wingRep c r D) = V D F :=
  LinearMap.toMatrix_toLin _ _ _

theorem wing_det (g : full m d) : (Wing.rep c r g).det = (det m d g).val := by
  change (Wing.mat c r g.val.toLinearMap).det = (LinearEquiv.det g.val).val
  rw [Wing.mat, LinearMap.det_toMatrix, LinearEquiv.coe_det]

theorem wingRep_special : wingRep c r D ∈ special m d ↔ D.parity = 0 := by
  rw [mem_special_iff, matrix_det, ← wing_det c r, wingRep_matrix, V_det]
  split_ifs with h <;> norm_num [h]

theorem wing_diag (a : c.finish.Blocks F) : Wing.rep c r (Wing.embed c r a).val = diag a :=
  Wing.rep_embed c r a

theorem wing_mul (a : c.finish.Blocks F) :
    (Wing.embed c r a).val * wingRep c r D = wingRep c r D * (Wing.embed c r (D.act a)).val := by
  apply Wing.rep_inj c r
  rw [map_mul, map_mul, wingRep_matrix, wing_diag, wing_diag, intertwine]

/-- The common scalar separates the two halves, even if some widths coincide. -/
def double (c : Cuts n) (F : Type u) [Field F] [CharZero F] : c.Blocks F := fun _ =>
  { val := (2 : F) • 1
    inv := (2 : F)⁻¹ • 1
    val_inv := by rw [Matrix.smul_mul, one_mul, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
    inv_val := by rw [Matrix.smul_mul, one_mul, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] }

theorem diag_double (c : Cuts n) : diag (double c F) =
    Matrix.fromBlocks ((2 : F) • 1) 0 0 ((2 : F)⁻¹ • 1) := by
  have hs (x : F) : Matrix.blockDiagonal' (x • (1 : (b : c.ends) →
      Matrix (Fin (c.width b)) (Fin (c.width b)) F)) = x • 1 := by
    rw [Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one]
  unfold diag
  congr 1
  · exact hs 2
  · exact (congrArg Matrix.transpose (hs 2⁻¹)).trans (by rw [Matrix.transpose_smul,
      Matrix.transpose_one])

theorem off_diagonal (M : Matrix (Pair c.finish) (Pair c.finish) F)
    (h : M * diag (double c.finish F) = diag (double c.finish F) * M) : M.toBlocks₁₂ = 0 := by
  rw [diag_double, ← M.fromBlocks_toBlocks, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply] at h
  have he := (Matrix.fromBlocks_inj.mp h).2.1
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_smul, mul_one,
    Matrix.smul_mul, one_mul] at he
  have hne : (2 : F)⁻¹ - 2 ≠ 0 := by norm_num
  exact (smul_eq_zero.mp (show ((2 : F)⁻¹ - 2) • M.toBlocks₁₂ = 0 by
    rw [sub_smul, he, sub_self])).resolve_left hne

theorem centralizer_special (g : full m d)
    (hg : ∀ a, g * (Wing.embed c r a).val = (Wing.embed c r a).val * g) : g ∈ special m d := by
  have hx := congrArg (Wing.rep c r) (hg (double c.finish F))
  rw [map_mul, map_mul, wing_diag] at hx
  have hzero := off_diagonal c _ hx
  have hi : Wing.rep c r g * Wing.rep c r g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [← (Wing.rep c r g).fromBlocks_toBlocks, ← (Wing.rep c r g⁻¹).fromBlocks_toBlocks,
    hzero, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hi
  have hmul := (Matrix.fromBlocks_inj.mp hi).1
  rw [Matrix.zero_mul, add_zero] at hmul
  have hy : (Wing.rep c r g).toBlocks₂₂ = (Wing.rep c r g⁻¹).toBlocks₁₁ᵀ := by
    ext i j
    exact Wing.rep_dual c r g (.inr i) (.inr j)
  rw [mem_special_iff, matrix_det, ← wing_det c r, ← (Wing.rep c r g).fromBlocks_toBlocks,
    hzero, Matrix.det_fromBlocks_zero₁₂, hy, Matrix.det_transpose, ← Matrix.det_mul, hmul,
    Matrix.det_one]

end Wings

/-! ## Moving between the rational model and charts in the matrix model -/

open MatrixModel

section Transport

variable {m : ℕ} {d : Fˣ} [NeZero (2 : F)]

def pull (m : ℕ) (d : Fˣ) : points m d →* full m d :=
  (special m d).subtype.comp (Comparison.specialEquiv m d).symm.toMonoidHom

theorem pull_injective : Function.Injective (pull m d) :=
  Subtype.val_injective.comp (Comparison.specialEquiv m d).symm.injective

theorem pull_mem (g : points m d) : pull m d g ∈ special m d :=
  ((Comparison.specialEquiv m d).symm g).property

theorem pull_entry (g : points m d) (i j : Index m) :
    matrix (pull m d g) i j = g.val.val (coord m i) (coord m j) := by
  change matrix ((Comparison.specialEquiv m d).symm g).val i j = _
  rw [← Comparison.rep_apply, ← Comparison.specialEquiv_apply, MulEquiv.apply_symm_apply]

end Transport

section Charts

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p)
  {m : ℕ} {d : K.Carrierˣ} (s : StandardFlag m d)

theorem chart_lift {X : Type u} (e : X → (standardParabolic K s).M) (he : Function.Surjective e)
    (σ : X → X) (hs : Function.Surjective σ) (g : full m d) (hg : g ∈ special m d)
    (h : ∀ x, pull m d (e x).val * g = g * pull m d (e (σ x)).val) :
    ∃ w : Lift (standardParabolic K s) (standardParabolic K s), ∀ x, w.levi (e x) = e (σ x) := by
  let v := (Comparison.specialEquiv m d ⟨g,hg⟩)⁻¹
  have hv : pull m d v = g⁻¹ := by
    unfold v
    rw [map_inv]
    change ((Comparison.specialEquiv m d).symm (Comparison.specialEquiv m d ⟨g,hg⟩)).val⁻¹ = _
    rw [MulEquiv.symm_apply_apply]
  have hc (x : X) : v * (e x).val * v⁻¹ = (e (σ x)).val := by
    apply pull_injective
    rw [map_mul, map_mul, hv, map_inv, hv, inv_inv, mul_assoc, h, ← mul_assoc, inv_mul_cancel,
      one_mul]
  refine ⟨⟨v, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩, fun x => Subtype.ext (hc x)⟩
  · obtain ⟨x, hx⟩ := he ⟨z,hz⟩
    have hz' : z = (e x).val := by rw [hx]
    rw [hz', hc]
    exact (e (σ x)).property
  · obtain ⟨y, hy⟩ := he ⟨v * z * v⁻¹,hz⟩
    obtain ⟨x, rfl⟩ := hs y
    have heq : v * z * v⁻¹ = v * (e x).val * v⁻¹ := by rw [hc, hy]
    rw [mul_left_inj, mul_right_inj] at heq
    rw [heq]
    exact (e x).property

/-- A full isometry inducing the signed action belongs to the special group
exactly when the exchanged dimension is even. -/
theorem wing_lift (c : Cuts m) (r : {r : K.Carrier // r ^ 2 = d.val})
    (e : c.finish.Blocks K.Carrier ≃ₜ* (standardParabolic K (Wing.flagWithWing c r)).M)
    (he : IsEvenWingChart K (d := d) c r e) (D : SignedBlocks c.finish.width) :
    (∃ w, IsEvenWingLift K (d := d) c r e D w) ↔ D.parity = 0 := by
  have : CharZero K.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) K.Carrier).injective
  have heq (a : c.finish.Blocks K.Carrier) : pull m d (e a).val = (Wing.embed c r a).val := by
    have hm : matrix (pull m d (e a).val) = matrix (Wing.embed c r a).val := by
      ext i j
      rw [pull_entry, he]
      exact congrFun (Wing.embed_apply c r a (Pi.single j 1)).symm i
    exact Subtype.ext (LinearEquiv.ext fun x =>
      LinearMap.congr_fun (LinearMap.toMatrix'.injective hm) x)
  rw [← wingRep_special c r D]
  constructor
  · rintro ⟨w, hw⟩
    let v := pull m d w.rep
    have hv (a : c.finish.Blocks K.Carrier) :
        v * (Wing.embed c r a).val = (Wing.embed c r (D.act a)).val * v := by
      have h : w.rep * (e a).val * w.rep⁻¹ = (e (D.act a)).val :=
        congrArg Subtype.val (hw a)
      have h' := congrArg (pull m d) h
      rw [map_mul, map_mul, map_inv, heq, heq] at h'
      exact mul_inv_eq_iff_eq_mul.mp h'
    have hc : wingRep c r D * v ∈ special m d := by
      apply centralizer_special c r
      intro a
      rw [mul_assoc, hv, ← mul_assoc, ← wing_mul, mul_assoc]
    exact (special m d).mul_mem_cancel_right (pull_mem w.rep) |>.mp hc
  · intro hg
    refine chart_lift K (Wing.flagWithWing c r) e e.surjective D.act
      (act_surjective D) (wingRep c r D) hg ?_
    intro a
    rw [heq, heq, wing_mul]

end Charts

/-! ## Paired and residual coordinates for a flag with common cuts -/

section Residual

variable {m : ℕ} (c : Cuts m) {d : Fˣ}

def pos (i : Cell c) : Fin m := ⟨c.start i.1 + i.2.val,
  (blockPos_lt_last (b := .oddSO) c i.1 i.2).trans_le (SplitBC.last_le c)⟩

def rest (i : Fin (m - c.last)) : Fin m := ⟨c.last + i.val, by omega⟩

theorem partition_bij : Function.Bijective (Sum.elim (pos c) (rest c)) := by
  have disj (i : Cell c) (j : Fin (m - c.last)) : pos c i ≠ rest c j := by
    have h : (pos c i).val < c.last := blockPos_lt_last (b := .oddSO) c i.1 i.2
    intro e
    rw [e] at h
    simp [rest] at h
  constructor
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (blockPos_injective (b := .oddSO) c (Fin.ext (congrArg (@Fin.val m) h)))
    · exact (disj i j h).elim
    · exact (disj j i h.symm).elim
    · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
  · intro i
    by_cases h : i.val < c.last
    · let j : SplitBC.Index .oddSO m := ⟨i.val, by simp only [SplitBC.size]; omega⟩
      obtain ⟨k,t,ht⟩ := exists_blockPos c (x := j) h
      exact ⟨.inl ⟨k,t⟩, Fin.ext (congrArg (@Fin.val (SplitBC.size .oddSO m)) ht)⟩
    · exact ⟨.inr ⟨i.val - c.last, by omega⟩, Fin.ext (Nat.add_sub_of_le (le_of_not_gt h))⟩

def slots : Cell c ⊕ Fin (m - c.last) ≃ Fin m :=
  Equiv.ofBijective _ (partition_bij c)

def axis : Pair c → Index m := Sum.map (some ∘ pos c) (some ∘ pos c)

abbrev All := Pair c ⊕ Index (m - c.last)

def order : All c ≃ Index m :=
  Equiv.ofBijective (Sum.elim (axis c) c.shift) (by
    have hi : Function.Injective (pos c) := fun _ _ h => Sum.inl.inj ((slots c).injective
      (show slots c (.inl _) = slots c (.inl _) from h))
    have hj : Function.Injective c.shift := by
      rintro ((_ | i) | (_ | i)) ((_ | j) | (_ | j)) h <;>
        simp [Cuts.shift, Fin.ext_iff] at h ⊢ <;> assumption
    have hd (i : Cell c) (j : Fin (m - c.last)) : pos c i ≠ rest c j := fun h =>
      Sum.inl_ne_inr ((slots c).injective (show slots c (.inl i) = slots c (.inr j) from h))
    have hd' (i : Pair c) (j : Index (m - c.last)) : axis c i ≠ c.shift j := by
      rcases i with i|i <;> rcases j with (_|j)|(_|j) <;> simp [axis, Cuts.shift] <;> exact hd i j
    constructor
    · rintro (i|i) (j|j) h
      · rcases i with i|i <;> rcases j with j|j <;> simp [axis, hi.eq_iff] at h ⊢ <;> exact h
      · exact (hd' i j h).elim
      · exact (hd' j i h.symm).elim
      · exact congrArg Sum.inr (hj h)
    · rintro ((_ | i) | (_ | i))
      · exact ⟨.inr (.inl none), rfl⟩
      · obtain ⟨p|q, rfl⟩ := (slots c).surjective i
        · exact ⟨.inl (.inl p),rfl⟩
        · exact ⟨.inr (.inl (some q)),rfl⟩
      · exact ⟨.inr (.inr none),rfl⟩
      · obtain ⟨p|q, rfl⟩ := (slots c).surjective i
        · exact ⟨.inl (.inr p),rfl⟩
        · exact ⟨.inr (.inr (some q)),rfl⟩)

theorem split_pairing (x y : Space m F) :
    pairing m d x y = (x ∘ axis c) ⬝ᵥ (y ∘ axis c ∘ Sum.swap) +
      pairing (m - c.last) d (x ∘ c.shift) (y ∘ c.shift) := by
  unfold pairing dotProduct
  rw [← (slots c).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_add_distrib, add_assoc]
  rfl

def frame (F : Type u) [Field F] : Module.Basis (All c) F (Space m F) :=
  (Pi.basisFun F (Index m)).reindex (order c).symm

theorem frame_repr (x : Space m F) : ⇑((frame c F).repr x) = x ∘ order c := by
  funext i
  rw [frame, Module.Basis.repr_reindex_apply]
  rfl

theorem frame_apply (i : All c) : frame c F i = Pi.single (order c i) 1 := by
  rw [frame, Module.Basis.reindex_apply, Pi.basisFun_apply]
  rfl

def joined (M : Matrix (Pair c) (Pair c) F) (h : full (m - c.last) d) :
    Module.End F (Space m F) :=
  Matrix.toLin (frame c F) (frame c F) (Matrix.fromBlocks M 0 0 (matrix h))

theorem joined_coords (M : Matrix (Pair c) (Pair c) F) (h : full (m - c.last) d)
    (x : Space m F) : joined c M h x ∘ order c =
      Sum.elim (M *ᵥ (x ∘ axis c)) (h.val (x ∘ c.shift)) := by
  rw [← frame_repr, joined, Matrix.repr_toLin, frame_repr, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, Matrix.zero_mulVec, zero_add, add_zero, matrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem joined_mul (M N : Matrix (Pair c) (Pair c) F) (g h : full (m - c.last) d) :
    (joined c M g).comp (joined c N h) = joined c (M * N) (g * h) := by
  have hm : matrix (g * h) = matrix g * matrix h :=
    LinearMap.toMatrix'_mul g.val.toLinearMap h.val.toLinearMap
  simp only [joined, ← Matrix.toLin_mul, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, hm]

variable (D : SignedBlocks c.width)

theorem paired_isometry (x y : Pair c → F) :
    (V D F *ᵥ x) ⬝ᵥ ((V D F *ᵥ y) ∘ Sum.swap) = x ⬝ᵥ (y ∘ Sum.swap) := by
  have hs : (V D F *ᵥ y) ∘ Sum.swap = V D F *ᵥ (y ∘ Sum.swap) := by
    funext i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct]
    rw [← (Equiv.sumComm (Cell c) (Cell c)).sum_comp]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * y j.swap) (V_swap D F i j)
  rw [hs, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    V_orthogonal, Matrix.one_mulVec]

theorem joined_isometry (h : full (m - c.last) d) (x y : Space m F) :
    pairing m d (joined c (V D F) h x) (joined c (V D F) h y) = pairing m d x y := by
  have hp (z : Space m F) : joined c (V D F) h z ∘ axis c = V D F *ᵥ (z ∘ axis c) :=
    funext fun i => congrFun (joined_coords c (V D F) h z) (.inl i)
  have hr (z : Space m F) : joined c (V D F) h z ∘ c.shift = h.val (z ∘ c.shift) :=
    funext fun i => congrFun (joined_coords c (V D F) h z) (.inr i)
  rw [split_pairing c, split_pairing c x y, ← Function.comp_assoc, hp, hp, hr, hr,
    paired_isometry]
  exact congrArg (_ + ·) (h.property (x ∘ c.shift) (y ∘ c.shift))

variable (d) [CharZero F]

def correction : full (m - c.last) d :=
  (component (m - c.last) d (sgn D.parity))⁻¹

def blockRep : full m d :=
  EpsilonHermitianForm.ofLinearMap (form_nondegenerate m d)
    (joined c (V D F) (correction c d D)) (joined_isometry c D _)

theorem blockRep_special : blockRep c d D ∈ special m d := by
  have he : (det (m - c.last) d (correction c d D)).val =
      if D.parity = 0 then 1 else -1 := by
    rw [correction, map_inv, sgn]
    split_ifs <;> simp [component, det_epsilon]
  apply Units.ext
  change (LinearEquiv.det (blockRep c d D).val).val = 1
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (frame c F)]
  change (LinearMap.toMatrix _ _ (joined c (V D F) (correction c d D))).det = _
  rw [joined, LinearMap.toMatrix_toLin, Matrix.det_fromBlocks_zero₂₁, matrix_det, he, V_det]
  split_ifs <;> simp

omit [CharZero F] in
theorem correction_conj (h : special (m - c.last) d) :
    h.val * correction c d D = correction c d D * (evenResidualAction D.parity h).val := by
  let k := component (m - c.last) d (sgn D.parity)
  change h.val * k⁻¹ = k⁻¹ * (k * h.val * k⁻¹)
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]

variable {d}

omit [CharZero F] in
theorem cell_mul (A : (b : c.ends) → Matrix (Fin (c.width b)) (Fin (c.width b)) F)
    (x : Cell c → F) (b : c.ends) (i : Fin (c.width b)) :
    (Matrix.blockDiagonal' A *ᵥ x) ⟨b,i⟩ = ∑ j, A b i j * x ⟨b,j⟩ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_eq_single b]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro b' hb'
    exact Finset.sum_eq_zero fun j _ => by
      rw [Matrix.blockDiagonal'_apply_ne A i j (Ne.symm hb'), zero_mul]

omit [CharZero F] in
theorem paired_formula (a : c.Blocks F) (x : Space m F) :
    (∑ i, (diag a *ᵥ (x ∘ axis c)) i • Pi.single (axis c i) 1) =
      c.pairedAction d (Cuts.leftAxis m 0) (Cuts.rightAxis m 0) a x := by
  have hl (b : c.ends) (j : Fin (c.width b)) : Cuts.leftAxis m (0 : F) (c.start b + j.val) =
      Pi.single (axis c (.inl ⟨b,j⟩)) 1 := by
    rw [Cuts.leftAxis, dite_eq_left (show c.start b + j.val < m from (pos c ⟨b,j⟩).isLt)]
    rfl
  have hr (b : c.ends) (j : Fin (c.width b)) : Cuts.rightAxis m (0 : F) (c.start b + j.val) =
      Pi.single (axis c (.inr ⟨b,j⟩)) 1 := by
    rw [Cuts.rightAxis, dite_eq_left (show c.start b + j.val < m from (pos c ⟨b,j⟩).isLt)]
    rfl
  have pl (i : Cell c) : pairing m d x (Pi.single (axis c (.inl i)) 1) =
      x (axis c (.inr i)) := by simp [pairing, axis, Pi.single_apply]
  have pr (i : Cell c) : pairing m d x (Pi.single (axis c (.inr i)) 1) =
      x (axis c (.inl i)) := by simp [pairing, axis, Pi.single_apply]
  rw [diag, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, zero_add,
    add_zero, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  unfold cellMatrix Cuts.pairedAction
  rw [Matrix.blockDiagonal'_transpose]
  simp only [Sum.elim_inl, Sum.elim_inr, cell_mul, Matrix.transpose_apply, Pi.inv_apply,
    Finset.sum_smul, hl, hr, pl, pr, Finset.sum_add_distrib]
  rfl

omit [CharZero F] in
theorem joined_diag (a : c.Blocks F) (h : full (m - c.last) d) (x : Space m F) :
    joined c (diag a) h x = c.blockAction a h x := by
  rw [joined, Matrix.toLin_apply, frame_repr, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    Matrix.zero_mulVec, zero_add, add_zero, matrix, LinearMap.toMatrix'_mulVec,
    Fintype.sum_sum_type, Cuts.blockAction]
  simp only [Sum.elim_inl, Sum.elim_inr, frame_apply]
  congr 1
  · exact paired_formula c a x
  · apply Finset.sum_congr rfl
    intro i _
    change h.val (x ∘ c.shift) i • Pi.single (c.shift i) (1 : F) = _
    funext j
    simp [Pi.single_apply, mul_ite]

end Residual

section BlockChart

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p)
  {m : ℕ} {d : K.Carrierˣ} (s : StandardFlag m d)
  (e : (s.cuts.Blocks K.Carrier × points (m - s.cuts.last) d) ≃ₜ*
      (standardParabolic K s).M) (he : IsEvenBlockChart K s e)

include he in
theorem pull_block (a : s.cuts.Blocks K.Carrier) (h : special (m - s.cuts.last) d) :
    (pull m d (e (a, Comparison.specialEquiv _ d h)).val).val.toLinearMap =
      joined s.cuts (diag a) h.val := by
  apply LinearMap.toMatrix'.injective
  ext i j
  change matrix (pull m d (e (a, Comparison.specialEquiv _ d h)).val) i j = _
  rw [pull_entry, he, LinearMap.toMatrix'_apply, joined_diag]

include he in
theorem block_lift (D : SignedBlocks s.cuts.width) : ∃ w, IsEvenBlockLift K s e D w := by
  have : CharZero K.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) K.Carrier).injective
  let e' := fun x : s.cuts.Blocks K.Carrier × special (m - s.cuts.last) d =>
    e (x.1, Comparison.specialEquiv _ d x.2)
  have hs : Function.Surjective e' := by
    intro z
    obtain ⟨⟨a,h⟩,rfl⟩ := e.surjective z
    obtain ⟨h,rfl⟩ := (Comparison.specialEquiv _ d).surjective h
    exact ⟨(a,h),rfl⟩
  let σ := Prod.map (D.act (F := K.Carrier))
    (evenResidualAction (m := m - s.cuts.last) (d := d) D.parity)
  have hσ : Function.Surjective σ := by
    rintro ⟨a,h⟩
    obtain ⟨a,rfl⟩ := act_surjective D a
    obtain ⟨h,rfl⟩ := (evenResidualAction D.parity).surjective h
    exact ⟨(a,h),rfl⟩
  have hc (x) : pull m d (e' x).val * blockRep s.cuts d D =
      blockRep s.cuts d D * pull m d (e' (σ x)).val := by
    obtain ⟨a,h⟩ := x
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    change (pull m d (e' (a,h)).val).val.toLinearMap.comp
        (joined s.cuts (V D K.Carrier) (correction s.cuts d D)) =
      (joined s.cuts (V D K.Carrier) (correction s.cuts d D)).comp
        (pull m d (e' (D.act a,evenResidualAction D.parity h)).val).val.toLinearMap
    dsimp only [e']
    rw [pull_block K s e he, pull_block K s e he, joined_mul, joined_mul, intertwine,
      correction_conj]
  obtain ⟨w,hw⟩ := chart_lift K s e' hs σ hσ _ (blockRep_special s.cuts d D) hc
  exact ⟨w, fun a h => hw (a,h)⟩

end BlockChart

end EvenSignedLift

/-- Connected lifts of the signed actions in both even orthogonal Levi charts. -/
theorem evenSignedLift : EvenSignedLiftStatement.{u} := by
  intro p _ K m d
  exact ⟨fun s _ e he D => EvenSignedLift.block_lift K s e he D,
    fun c r e he D => EvenSignedLift.wing_lift K c r e he D⟩

end Langlands.Endoscopy.Tempered
