import Langlands.Shimura.Unitary.HarrisBallLeviAction
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # The block coordinates of the Harris ball Levi -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Matrix

variable {r : ℕ}

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "last" => Fin.last r
local notation "J" => signatureMatrix (r + 1) r

private theorem signatureMatrix_eq_ballLevi : J = ballLevi (1 : M) (-1) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp [signatureMatrix, Matrix.diagonal_apply, Matrix.one_apply, Fin.castSucc_ne_last]
  exact (Fin.castSucc_ne_last _).symm

private theorem ballLevi_commute_signature (P : M) (c : ℂ) : ballLevi P c * J = J * ballLevi P c := by
  rw [signatureMatrix_eq_ballLevi, ballLevi_mul, ballLevi_mul, one_mul, mul_one, mul_comm c (-1)]

private theorem ballLevi_star (P : M) (c : ℂ) : star (ballLevi P c) = ballLevi (star P) (star c) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp [Matrix.star_apply]

private theorem ballLevi_injective : Function.Injective (fun p : M × ℂ => ballLevi p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · ext i j
    simpa only [ballLevi_castSucc_castSucc] using congrFun₂ h i.castSucc j.castSucc
  · simpa only [ballLevi_last_last] using congrFun₂ h last last

private theorem ballLevi_eq_of_commute_signature {a : A} (h : a * J = J * a) :
    ballLevi (a.submatrix Fin.castSucc Fin.castSucc) (a last last) = a := by
  have hcol (i : Fin r) : a i.castSucc last = 0 := by
    have hij := congrFun₂ h i.castSucc last
    rw [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
    simp only [Fin.val_last, lt_irrefl, ite_false, Fin.val_castSucc, Fin.is_lt, ite_true,
      mul_neg, mul_one, one_mul] at hij
    exact CharZero.neg_eq_self_iff.mp hij
  have hrow (i : Fin r) : a last i.castSucc = 0 := by
    have hij := congrFun₂ h last i.castSucc
    rw [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
    simp only [Fin.val_last, lt_irrefl, ite_false, Fin.val_castSucc, Fin.is_lt, ite_true,
      neg_mul, mul_one, one_mul] at hij
    exact CharZero.neg_eq_self_iff.mp hij.symm
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp [hcol, hrow]

/-- The centralizer of the signature matrix in the complex general linear group is the
invertible Levi subgroup. -/
abbrev ballComplexLeviGroup (r : ℕ) : Subgroup (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)ˣ :=
  Subgroup.centralizer {signatureUnit (r + 1) r}

private def ballLeviUnits (P : Mˣ) (c : ℂˣ) : Aˣ where
  val := ballLevi (P : M) (c : ℂ)
  inv := ballLevi ((P⁻¹ : Mˣ) : M) ((c⁻¹ : ℂˣ) : ℂ)
  val_inv := by rw [ballLevi_mul, Units.mul_inv, Units.mul_inv, ballLevi_one]
  inv_val := by rw [ballLevi_mul, Units.inv_mul, Units.inv_mul, ballLevi_one]

private theorem ballLeviUnits_mem (P : Mˣ) (c : ℂˣ) : ballLeviUnits P c ∈ ballComplexLeviGroup r := by
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  apply Units.ext
  exact ballLevi_commute_signature (P : M) (c : ℂ)

variable (r) in
/-- The complex Levi is the product of the general linear group on the first `r` coordinates
and the scalar units on the last coordinate. -/
def ballComplexLeviEquiv : (Mˣ × ℂˣ) ≃* ballComplexLeviGroup r := by
  let f : (Mˣ × ℂˣ) →* ballComplexLeviGroup r :=
    { toFun := fun p => ⟨ballLeviUnits p.1 p.2, ballLeviUnits_mem p.1 p.2⟩
      map_one' := by
        apply Subtype.ext
        apply Units.ext
        exact ballLevi_one
      map_mul' := by
        intro p q
        apply Subtype.ext
        apply Units.ext
        exact (ballLevi_mul _ _ _ _).symm }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro p q hpq
    have hpq' := congrArg (fun u : ballComplexLeviGroup r => u.val.val) hpq
    have h : ((p.1 : M), (p.2 : ℂ)) = ((q.1 : M), (q.2 : ℂ)) := by
      apply ballLevi_injective
      exact hpq'
    exact Prod.ext (Units.ext (congrArg Prod.fst h)) (Units.ext (congrArg Prod.snd h))
  · intro u
    let parts : A → M × ℂ := fun a => (a.submatrix Fin.castSucc Fin.castSucc, a last last)
    let p := parts u.val.val
    let q := parts (u⁻¹).val.val
    have hb (v : ballComplexLeviGroup r) :
        ballLevi (parts v.val).1 (parts v.val).2 = (v.val : A) := by
      apply ballLevi_eq_of_commute_signature
      exact congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp v.property)
    have hpq : p * q = 1 := by
      apply ballLevi_injective
      change ballLevi (p.1 * q.1) (p.2 * q.2) = ballLevi (1 : M) 1
      dsimp only [p, q]
      rw [← ballLevi_mul, ballLevi_one, hb u, hb u⁻¹]
      exact u.val.val_inv
    have hqp : q * p = 1 := by
      apply ballLevi_injective
      change ballLevi (q.1 * p.1) (q.2 * p.2) = ballLevi (1 : M) 1
      dsimp only [p, q]
      rw [← ballLevi_mul, ballLevi_one, hb u⁻¹, hb u]
      exact u.val.inv_val
    refine ⟨(⟨p.1, q.1, congrArg Prod.fst hpq, congrArg Prod.fst hqp⟩,
      ⟨p.2, q.2, congrArg Prod.snd hpq, congrArg Prod.snd hqp⟩), ?_⟩
    apply Subtype.ext
    apply Units.ext
    exact hb u

/-- The Levi embedding has the two given blocks as matrix coordinates. -/
theorem ballComplexLeviEquiv_val (P : Mˣ) (c : ℂˣ) :
    ((ballComplexLeviEquiv r (P, c)).val : A) = ballLevi (P : M) (c : ℂ) :=
  rfl

/-- The matrix inverse of a complex Levi point in block coordinates. -/
theorem ballLevi_inv (P : Mˣ) (c : ℂˣ) :
    (ballLevi (P : M) (c : ℂ))⁻¹ = ballLevi ((P⁻¹ : Mˣ) : M) ((c⁻¹ : ℂˣ) : ℂ) :=
  (Matrix.coe_units_inv (ballLeviUnits P c)).symm

/-- An invertible complex Levi matrix can be written in invertible block coordinates. -/
theorem exists_ballLevi_of_mem_complexLeviSet {a : A} (ha : a ∈ ballComplexLeviSet r) :
    ∃ (P : Mˣ) (c : ℂˣ), a = ballLevi (P : M) (c : ℂ) := by
  let u := ha.1.unit
  have hu : u ∈ ballComplexLeviGroup r := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply Units.ext
    change (u : A) * J = J * (u : A)
    rw [show (u : A) = a from ha.1.unit_spec]
    exact ha.2
  let p := (ballComplexLeviEquiv r).symm ⟨u, hu⟩
  exact ⟨p.1, p.2, ha.1.unit_spec.symm.trans
    ((congrArg (fun u : ballComplexLeviGroup r => (u.val : A))
      ((ballComplexLeviEquiv r).apply_symm_apply ⟨u, hu⟩)).symm.trans
      (ballComplexLeviEquiv_val p.1 p.2))⟩

/-- On the Levi, the compact stabilizer is given by the unitary equations on both blocks. -/
theorem ballLevi_mem_stabilizerSet_iff (P : M) (c : ℂ) :
    ballLevi P c ∈ ballStabilizerSet r ↔ star P * P = 1 ∧ star c * c = 1 := by
  have horigin : harrisBallCoordinates (ballLevi P c, 0) = 0 := by
    funext i
    rw [harrisBallCoordinates_zero_apply, ballLevi_castSucc_last, zero_div]
    rfl
  have hform : star (ballLevi P c) * J * ballLevi P c = J ↔
      star P * P = 1 ∧ star c * c = 1 := by
    rw [ballLevi_star, signatureMatrix_eq_ballLevi, ballLevi_mul, ballLevi_mul, mul_one,
      mul_neg, neg_mul, mul_one]
    constructor
    · intro h
      have he : (star P * P, -(star c * c)) = ((1 : M), (-1 : ℂ)) := ballLevi_injective h
      exact ⟨congrArg Prod.fst he, neg_inj.mp (congrArg Prod.snd he)⟩
    · rintro ⟨hP, hc⟩
      rw [hP, hc]
  exact ⟨fun h => hform.mp h.1, fun h => ⟨hform.mpr h, horigin⟩⟩

end Langlands.Shimura
