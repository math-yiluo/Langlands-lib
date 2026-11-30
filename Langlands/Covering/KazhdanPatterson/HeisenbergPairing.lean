import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Langlands.Group.Center.CommGroup

/-! # The commutator pairing of a group whose commutators are central -/

namespace Langlands.KazhdanPatterson

open scoped commutatorElement

universe u

variable {N : Type u} [Group N]

export Langlands.Group.Center (centerCommGroup)

attribute [local instance] Langlands.Group.Center.centerCommGroup

/-- Every commutator of `N` is central. -/
def CommutatorsCentral (N : Type u) [Group N] : Prop :=
  ∀ x y : N, ⁅x, y⁆ ∈ Subgroup.center N

variable (h : CommutatorsCentral N)

include h in
/-- With central commutators, the commutator is multiplicative in the first variable. -/
theorem commutatorElement_mul_left_of_central (x y z : N) : ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, Subgroup.mem_center_iff.mp (h y z) x,
    mul_inv_cancel_right, Subgroup.mem_center_iff.mp (h y z) ⁅x, z⁆]

include h in
/-- With central commutators, the commutator is multiplicative in the second variable. -/
theorem commutatorElement_mul_right_of_central (x y z : N) : ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅x, y⁆ y,
    Subgroup.mem_center_iff.mp (h x z) y, ← mul_assoc, mul_inv_cancel_right]

theorem commutatorElement_eq_one_of_mem_center_left {x : N} (hx : x ∈ Subgroup.center N) (y : N) :
    ⁅x, y⁆ = 1 :=
  commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hx y).symm

theorem commutatorElement_eq_one_of_mem_center_right (x : N) {y : N} (hy : y ∈ Subgroup.center N) :
    ⁅x, y⁆ = 1 :=
  commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hy x)

/-- The commutator with a fixed first entry, as a homomorphism into the centre. -/
def commutatorRight (x : N) : N →* Subgroup.center N where
  toFun y := ⟨⁅x, y⁆, h x y⟩
  map_one' := Subtype.ext (commutatorElement_one_right x)
  map_mul' y z := Subtype.ext (commutatorElement_mul_right_of_central h x y z)

/-- The commutator pairing on the quotient by the centre, with values in the centre. -/
def commutatorPairing : N ⧸ Subgroup.center N →* (N ⧸ Subgroup.center N →* Subgroup.center N) :=
  QuotientGroup.lift (Subgroup.center N)
    { toFun := fun x => QuotientGroup.lift (Subgroup.center N) (commutatorRight h x) (fun y hy =>
        MonoidHom.mem_ker.mpr (Subtype.ext (commutatorElement_eq_one_of_mem_center_right x hy)))
      map_one' := by
        ext y
        exact commutatorElement_one_left y
      map_mul' := fun x y => by
        ext z
        exact commutatorElement_mul_left_of_central h x y z }
    (fun x hx => by
      apply MonoidHom.mem_ker.mpr
      ext y
      exact commutatorElement_eq_one_of_mem_center_left hx y)

@[simp]
theorem coe_commutatorPairing_mk (x y : N) :
    ((commutatorPairing h (x : N ⧸ Subgroup.center N) (y : N ⧸ Subgroup.center N) :
      Subgroup.center N) : N) = ⁅x, y⁆ := rfl

/-- The pairing is alternating. -/
theorem commutatorPairing_self (q : N ⧸ Subgroup.center N) : commutatorPairing h q q = 1 := by
  induction q using QuotientGroup.induction_on with
  | H x => exact Subtype.ext (commutatorElement_self x)

/-- The pairing is skew-symmetric. -/
theorem commutatorPairing_swap (q r : N ⧸ Subgroup.center N) :
    commutatorPairing h q r = (commutatorPairing h r q)⁻¹ := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    induction r using QuotientGroup.induction_on with
    | H y => exact Subtype.ext (commutatorElement_inv y x).symm

/-- The pairing is nondegenerate: an element pairing trivially with everything is trivial. -/
theorem eq_one_of_commutatorPairing_eq_one {q : N ⧸ Subgroup.center N}
    (hq : ∀ r, commutatorPairing h q r = 1) : q = 1 := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    apply (QuotientGroup.eq_one_iff x).mpr
    rw [Subgroup.mem_center_iff]
    intro y
    have hy := congrArg Subtype.val (hq (y : N ⧸ Subgroup.center N))
    exact (commutatorElement_eq_one_iff_commute.mp hy).symm

/-- The pairing, as a map to homomorphisms, is injective. -/
theorem commutatorPairing_injective : Function.Injective (commutatorPairing h) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  exact eq_one_of_commutatorPairing_eq_one h fun r => by rw [hq]; rfl

include h in
/-- The quotient by the centre is commutative. -/
theorem quotient_center_mul_comm (q r : N ⧸ Subgroup.center N) : q * r = r * q := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    induction r using QuotientGroup.induction_on with
    | H y =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      have : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
        simp only [commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc]
      rw [this]
      exact h _ _

include h in
/-- If every commutator lies in a subgroup `A`, so does every value of the pairing. -/
theorem commutatorPairing_mem {A : Subgroup N} (hA : ∀ x y : N, ⁅x, y⁆ ∈ A)
    (q r : N ⧸ Subgroup.center N) : ((commutatorPairing h q r : Subgroup.center N) : N) ∈ A := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    induction r using QuotientGroup.induction_on with
    | H y => exact hA x y

end Langlands.KazhdanPatterson
