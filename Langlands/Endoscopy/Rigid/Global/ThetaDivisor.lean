import Langlands.Endoscopy.Rigid.Global.ThetaResolution

/-! # Lifting a multiple of a divisor map to the norm on chosen places -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Theta

open Galois
open scoped Classical

universe u v

namespace Presentation

variable {Q K : Type u} {A : Type v} {n : ℕ} {X : Type u}
  [Group Q] [Field K] [CommGroup A] [AddCommGroup X] [DistribMulAction Q X]
  (R : Presentation Q K A n X)

/-- Reconstruct the identity row, scaled by `n`, inside the permutation kernel. -/
def row : X →+ X where
  toFun x := ∑ j, R.coord x 1 j • R.β 1 j
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]

theorem sum_row [Fintype Q] (x : X) : ∑ q : Q, q • R.row (q⁻¹ • x) = n • x := by
  simp only [row, AddMonoidHom.coe_mk, ZeroHom.coe_mk, R.shift, inv_inv, mul_one,
    Finset.smul_sum, smul_comm _ (_ : ℤ), R.smul_β, R.expansion]

theorem row_β (g q : Q) (j : Col A) :
    ∃ x : X, R.row (g • R.β q j) = n • x := by
  refine ⟨if g * q = 1 then R.β 1 j else 0, ?_⟩
  by_cases h : g * q = 1 <;> simp [row, R.smul_β, R.entry, h, ite_smul]

end Presentation

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F}

local notation "Q" => i.level.Quot
local notation "W" => i.PlacesAbove ι
local notation "N" => i.level.order.val
local notation "K" => AlgebraicClosure F

/-- A divisor on the chosen lifts, with the norm specified against arbitrary
integer test functions on all places over the finite set. -/
structure DivisorLift {A : Type v} [CommGroup A] {X : Type u} [AddCommGroup X]
    [DistribMulAction i.level.Quot X] (R : Presentation Q K A N X)
    (d : X →+ (W → ℤ)) where
  weight : X →+ (↥i.places → ℤ)
  degree : ∀ x, ∑ v, weight x v = 0
  divisible : ∀ q j v, (N : ℤ) ∣ weight (R.β q j) v
  norm : ∀ (x : X) (f : W → ℤ),
    ∑ q : Q, ∑ v : ↥i.places, f (i.placeAt ι q v) * weight (q⁻¹ • x) v =
      N * ∑ w : W, f w * d x w

variable {A : Type v} [CommGroup A] {X : Type u} [AddCommGroup X] [DistribMulAction i.level.Quot X]
  (R : Presentation i.level.Quot (AlgebraicClosure F) A i.level.order.val X)
  (d : X →+ (i.PlacesAbove ι → ℤ))

private theorem initial_norm (he : ∀ (q : Q) x w, d (q • x) (i.shift ι q w) = d x w)
    (x : X) (f : W → ℤ) :
    ∑ q : Q, ∑ w : W, f (i.shift ι q w) * d (R.row (q⁻¹ • x)) w =
      N * ∑ w : W, f w * d x w := by
  have h (q : Q) : (∑ w : W, f (i.shift ι q w) * d (R.row (q⁻¹ • x)) w) =
      ∑ w : W, f w * d (q • R.row (q⁻¹ • x)) w := by
    let e : W ≃ W := ⟨i.shift ι q, i.shift ι q⁻¹,
      fun w => by rw [← Index.shift_mul, inv_mul_cancel, Index.shift_one],
      fun w => by rw [← Index.shift_mul, mul_inv_cancel, Index.shift_one]⟩
    apply Fintype.sum_equiv e
    intro w
    simp only [e, Equiv.coe_fn_mk, he]
  simp_rw [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum, ← Finset.sum_apply, ← map_sum, R.sum_row, map_nsmul]
  simp [mul_left_comm]

private theorem move_norm (g : Q) (w : W) (v : ↥i.places) (hg : i.placeAt ι g w.1 = w)
    (hv : g • i.liftPlace ι v.val = i.liftPlace ι v.val)
    (x : X) (f : W → ℤ) :
    ∑ q : Q, (f (i.placeAt ι q w.1) * d (R.row (g • q⁻¹ • x)) w +
      f (i.placeAt ι q v) * (d (R.row (q⁻¹ • x)) w - d (R.row (g • q⁻¹ • x)) w)) =
    ∑ q : Q, f (i.shift ι q w) * d (R.row (q⁻¹ • x)) w := by
  have reindex (a : ↥i.places) :
      (∑ q : Q, f (i.placeAt ι q a) * d (R.row (g • q⁻¹ • x)) w) =
      ∑ q : Q, f (i.shift ι q (i.placeAt ι g a)) * d (R.row (q⁻¹ • x)) w := by
    symm
    apply Fintype.sum_equiv (Equiv.mulRight g)
    intro q
    simp [Index.shift_placeAt, mul_smul]
  have fixed (q : Q) : i.shift ι q (i.placeAt ι g v) = i.placeAt ι q v := by
    simp only [Index.shift, Index.placeAt, hv]
    rfl
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    reindex, hg, fixed, sub_self, add_zero]

/-- The lifting and support correction for an equivariant degree-zero divisor. -/
theorem exists_divisorLift (hi : i.Admissible ι) (hd : ∀ x, ∑ w, d x w = 0)
    (he : ∀ (q : Q) x w, d (q • x) (i.shift ι q w) = d x w) :
    Nonempty (DivisorLift R d) := by
  let g (w : W) := (i.tateSection ι w.1.val).rep w.2
  have hg (w : W) : i.placeAt ι (g w) w.1 = w := by
    have h : g w • i.liftPlace ι w.1.val = w.2 := by
      change (QuotientGroup.mk (g w * 1) : i.Above ι w.1.val) = w.2
      rw [mul_one]
      exact (i.tateSection ι w.1.val).proj w.2
    simp [Index.placeAt, h]
  have fix (w : W) : ∃ v : ↥i.places, g w • i.liftPlace ι v.val = i.liftPlace ι v.val := by
    obtain ⟨v, hv, h⟩ := (i.coversElements_iff ι).mp hi.2.2.2.2.2.2 (g w)
    exact ⟨⟨v, hv⟩, h⟩
  choose u hu using fix
  let b (x : X) (w : W) := d (R.row x) w
  let p : X →+ (↥i.places → ℤ) := {
    toFun x v := ∑ w : W, ((if w.1 = v then b (g w • x) w else 0) +
      (if u w = v then b x w - b (g w • x) w else 0))
    map_zero' := by ext v; simp [b]
    map_add' := by
      intro x y
      funext v
      rw [Pi.add_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      simp only [b, smul_add, map_add, Pi.add_apply]
      split_ifs <;> ring }
  have pair (x : X) (f : ↥i.places → ℤ) :
      ∑ v : ↥i.places, f v * p x v = ∑ w : W,
        (f w.1 * b (g w • x) w + f (u w) * (b x w - b (g w • x) w)) := by
    simp only [p, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_add, mul_ite, Finset.sum_add_distrib]
  refine ⟨⟨p, fun x => ?_, fun q j v => ?_, fun x f => ?_⟩⟩
  · simpa [b, hd] using pair x (fun _ => 1)
  · have hb (a : Q) (w : W) : (N : ℤ) ∣ b (a • R.β q j) w := by
      obtain ⟨x, hx⟩ := R.row_β a q j
      simp [b, hx]
    apply Finset.dvd_sum
    intro w _
    have h := hb (g w) w
    have h' := hb 1 w
    rw [one_smul] at h'
    split_ifs <;> simp only [zero_add, add_zero, dvd_zero, h, h', dvd_sub h' h, add_sub_cancel]
  · simp_rw [pair _ (fun v => f (i.placeAt ι _ v))]
    rw [Finset.sum_comm, ← initial_norm R d he, Finset.sum_comm (s := Finset.univ (α := Q))]
    exact Finset.sum_congr rfl fun w _ => move_norm R d (g w) w (u w) (hg w) (hu w) x f

namespace DivisorLift

variable {R d} (P : DivisorLift R d)

theorem norm_at (x : X) (w : W) :
    ∑ q : Q, ∑ v : ↥i.places, (if i.placeAt ι q v = w then P.weight (q⁻¹ • x) v else 0) =
      N * d x w := by
  simpa [ite_mul] using P.norm x (fun t => if t = w then 1 else 0)

theorem prod_norm {C : Type*} [CommGroup C] (x : X) (z : W → C) :
    ∏ q : Q, ∏ v : ↥i.places, z (i.placeAt ι q v) ^ P.weight (q⁻¹ • x) v =
      (∏ w : W, z w ^ d x w) ^ N := by
  rw [← Finset.prod_pow]
  have zs {T : Type u} [Fintype T] (a : C) (b : T → ℤ) : a ^ (∑ t, b t) = ∏ t, a ^ b t := by
    let m : Multiplicative ℤ →* C := {
      toFun x := a ^ x.toAdd
      map_one' := zpow_zero a
      map_mul' x y := zpow_add a x.toAdd y.toAdd }
    change m (Multiplicative.ofAdd (∑ t, b t)) = _
    rw [ofAdd_sum, map_prod]
    rfl
  have e (w : W) : (z w ^ d x w) ^ N = z w ^ (↑N * d x w : ℤ) := by
    rw [mul_comm, zpow_mul, zpow_natCast]
  simp_rw [e, ← P.norm_at, zs]
  rw [Finset.prod_comm (s := Finset.univ (α := W))]
  apply Finset.prod_congr rfl
  intro q _
  rw [Finset.prod_comm (s := Finset.univ (α := W))]
  simp

end DivisorLift
end Langlands.Endoscopy.Rigid.Global.Theta
