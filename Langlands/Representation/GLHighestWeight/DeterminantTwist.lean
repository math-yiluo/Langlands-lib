import Langlands.Representation.GLHighestWeight.Irreducible
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Determinant twists of the polynomial highest weight model

Adjacent differences of a decreasing integral weight give nonnegative exponents of
principal minors. A determinant twist by the last entry recovers the original weight.
-/

noncomputable section

open scoped BigOperators Matrix
open Matrix (GeneralLinearGroup)
open Matrix.GeneralLinearGroup (det scalar)

set_option autoImplicit false

namespace Langlands.Representation.GLHighestWeight

variable {I : Type*} {n : ℕ}

/-- The shift used to turn an integral weight into a polynomial weight. -/
def weightShift (wt : I → Fin (n + 1) → ℤ) (i : I) : ℤ := wt i (Fin.last n)

/-- The nonnegative exponents given by adjacent differences in a decreasing weight. -/
def weightExponents (wt : I → Fin (n + 1) → ℤ) (i : I) : Fin (n + 1) → ℕ :=
  Fin.snoc (fun j => (wt i j.castSucc - wt i j.succ).toNat) 0

theorem hwWeight_weightExponents (wt : I → Fin (n + 1) → ℤ)
    (hwt : ∀ i, Antitone (wt i)) (i : I) (j : Fin (n + 1)) :
    (hwWeight (weightExponents wt) i j : ℤ) + weightShift wt i = wt i j := by
  obtain ⟨k, hk⟩ := j
  refine Nat.decreasingInduction (motive := fun m hm =>
    (hwWeight (weightExponents wt) i ⟨m, Nat.lt_succ_of_le hm⟩ : ℤ) + weightShift wt i =
      wt i ⟨m, Nat.lt_succ_of_le hm⟩) ?_ ?_ (Nat.le_of_lt_succ hk)
  · intro m hm ih
    let c : Fin n := ⟨m, Nat.lt_of_succ_le hm⟩
    change (hwWeight (weightExponents wt) i c.castSucc : ℤ) + weightShift wt i = wt i c.castSucc
    change (hwWeight (weightExponents wt) i c.succ : ℤ) + weightShift wt i = wt i c.succ at ih
    have hsplit : Finset.univ.filter (fun a : Fin (n + 1) => c.castSucc ≤ a) =
        insert c.castSucc (Finset.univ.filter (fun a => c.succ ≤ a)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rw [Fin.ext_iff]
      change m ≤ a.val ↔ a.val = m ∨ m + 1 ≤ a.val
      omega
    have hnext : c.castSucc < c.succ := Fin.castSucc_lt_succ
    have hc : c.castSucc ∉ Finset.univ.filter (fun a => c.succ ≤ a) := by
      intro h
      exact hnext.not_ge (Finset.mem_filter.mp h).2
    have hdiff : 0 ≤ wt i c.castSucc - wt i c.succ :=
      sub_nonneg.mpr (hwt i hnext.le)
    rw [hwWeight, hsplit, Finset.sum_insert hc, Nat.cast_add,
      show weightExponents wt i c.castSucc = _ from Fin.snoc_castSucc ..,
      Int.toNat_of_nonneg hdiff, add_assoc]
    change wt i c.castSucc - wt i c.succ +
      ((hwWeight (weightExponents wt) i c.succ : ℤ) + weightShift wt i) = _
    rw [ih]
    ring
  · have hlast : Finset.univ.filter (fun a : Fin (n + 1) => Fin.last n ≤ a) =
        {Fin.last n} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => le_antisymm (Fin.le_last a) h, fun h => h ▸ le_rfl⟩
    change (hwWeight (weightExponents wt) i (Fin.last n) : ℤ) + weightShift wt i = _
    rw [hwWeight, hlast]
    simp [weightExponents, weightShift]
    rfl

variable [Fintype I] [DecidableEq I] (e : I → Fin n → ℕ) (c : I → ℤ)

section Ring

variable {S T : Type*} [CommRing S] [Algebra ℚ S] [CommRing T] [Algebra ℚ T]

private def detCharacter (g : I → GeneralLinearGroup (Fin n) S) : Sˣ :=
  ∏ i, det (g i) ^ c i

/-- The polynomial model multiplied by a product of integral powers of determinants. -/
def hwTwist :
    (I → GeneralLinearGroup (Fin n) S) →* GeneralLinearGroup (Fin (hwDim e)) S :=
  MonoidHom.toHomUnits
    { toFun := fun g => (detCharacter c g : S) • hwEval e (fun i => (g i).val)
      map_one' := by
        change (detCharacter c (1 : I → GeneralLinearGroup (Fin n) S) : S) •
          hwEval e (1 : I → Matrix (Fin n) (Fin n) S) = 1
        simp [detCharacter, hwEval_one]
      map_mul' := fun g h => by
        have hdet : detCharacter c (g * h) = detCharacter c g * detCharacter c h := by
          simp only [detCharacter, Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib]
        rw [hdet, Units.val_mul, show (fun i => ((g * h) i).val) =
          (fun i => (g i).val) * (fun i => (h i).val) from rfl, hwEval_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (↑(detCharacter c g) : S)] }

theorem hwTwist_apply (g : I → GeneralLinearGroup (Fin n) S) :
    (hwTwist e c g).val = (detCharacter c g : S) • hwEval e (fun i => (g i).val) := rfl

theorem hwTwist_map (f : S →+* T) (g : I → GeneralLinearGroup (Fin n) S) :
    hwTwist e c (fun i => Matrix.GeneralLinearGroup.map f (g i)) =
      Matrix.GeneralLinearGroup.map f (hwTwist e c g) := by
  apply Units.ext
  have hdet : detCharacter c (fun i => Matrix.GeneralLinearGroup.map f (g i)) =
      Units.map f (detCharacter c g) := by
    simp only [detCharacter, Matrix.GeneralLinearGroup.map_det, map_prod, map_zpow]
  change (hwTwist e c (fun i => Matrix.GeneralLinearGroup.map f (g i))).val =
    (hwTwist e c g).val.map f
  rw [hwTwist_apply, hwTwist_apply, hdet]
  change f (detCharacter c g).val • hwEval e (fun i => (g i).val.map f) = _
  rw [hwEval_map]
  exact (Matrix.map_smul' f _ _ (map_mul f)).symm

/-- The exponent for the action of simultaneous scalar matrices. -/
def hwTwistDegree : ℤ := (hwDegree e).toNat + ∑ i, (n : ℤ) * c i

theorem hwTwist_scalar (t : Sˣ) :
    hwTwist e c (fun _ => scalar (Fin n) t) = scalar (Fin (hwDim e)) (t ^ hwTwistDegree e c) := by
  have hscalar (m : ℕ) (u : Sˣ) :
      (scalar (Fin m) u).val = (u : S) • (1 : Matrix (Fin m) (Fin m) S) := by
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hprod (s : Finset I) : ∏ i ∈ s, t ^ ((n : ℤ) * c i) = t ^ (∑ i ∈ s, (n : ℤ) * c i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]
  have hdet : detCharacter c (fun _ => scalar (Fin n) t) = t ^ (∑ i, (n : ℤ) * c i) := by
    simpa only [detCharacter, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
      zpow_mul, zpow_natCast] using hprod Finset.univ
  apply Units.ext
  rw [hwTwist_apply, hdet, show (fun _ : I => (scalar (Fin n) t).val) =
    (fun _ => (t : S) • (1 : Matrix (Fin n) (Fin n) S)) from funext fun _ => hscalar n t,
    hwEval_smul_one, hscalar, hwTwistDegree, zpow_add, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val, smul_smul, mul_comm]

/-- The matrix of the differential of the determinant-twisted model. -/
def hwTwistLie (Z : I → Matrix (Fin n) (Fin n) S) : Matrix (Fin (hwDim e)) (Fin (hwDim e)) S :=
  hwLie e Z + (∑ i, (c i : S) * (Z i).trace) • 1

theorem hwTwistLie_map (f : S →+* T) (Z : I → Matrix (Fin n) (Fin n) S) :
    hwTwistLie e c (fun i => (Z i).map f) = (hwTwistLie e c Z).map f := by
  change hwTwistLie e c (fun i => (Z i).map f) = f.mapMatrix (hwTwistLie e c Z)
  simp only [hwTwistLie, hwLie, map_add, map_sum, RingHom.mapMatrix_apply, Matrix.map_smul' f
    _ _ (map_mul f), Matrix.map_apply, Matrix.map_map, Matrix.trace, Matrix.diag,
    map_mul, map_intCast]
  rw [show (⇑f ∘ ⇑(algebraMap ℚ S)) = ⇑(algebraMap ℚ T) from funext f.map_rat_algebraMap,
    show (1 : Matrix (Fin (hwDim e)) (Fin (hwDim e)) S).map f = 1 from map_one f.mapMatrix]

private def firstOrderUnit (ε : S) (hε : ε * ε = 0) : Multiplicative S →* Sˣ :=
  MonoidHom.toHomUnits
    { toFun := fun x => 1 + ε * x.toAdd
      map_one' := by change 1 + ε * 0 = 1; simp
      map_mul' := fun x y => by
        change 1 + ε * (x.toAdd + y.toAdd) = (1 + ε * x.toAdd) * (1 + ε * y.toAdd)
        linear_combination -(x.toAdd * y.toAdd) * hε }

/-- Evaluation at a square-zero perturbation of the identity gives the differential. -/
theorem hwTwist_one_add_smul (ε : S) (hε : ε * ε = 0)
    (Z : I → Matrix (Fin n) (Fin n) S) (u : I → GeneralLinearGroup (Fin n) S)
    (hu : ∀ i, (u i).val = 1 + ε • Z i) :
    (hwTwist e c u).val = 1 + ε • hwTwistLie e c Z := by
  have hd (i : I) : det (u i) = firstOrderUnit ε hε (Multiplicative.ofAdd (Z i).trace) := by
    apply Units.ext
    change (u i).val.det = 1 + ε * (Z i).trace
    rw [hu, Matrix.det_one_add_smul, pow_two, hε, mul_zero, add_zero, mul_comm (Z i).trace]
  have hc : detCharacter c u =
      firstOrderUnit ε hε (Multiplicative.ofAdd (∑ i, (c i : S) * (Z i).trace)) := by
    simp only [detCharacter, hd, ← map_zpow, ← map_prod, ← ofAdd_zsmul,
      ← ofAdd_sum, zsmul_eq_mul]
  rw [hwTwist_apply, hc, show (fun i => (u i).val) = 1 + ε • Z by exact funext hu,
    hwEval_one_add_smul e ε hε]
  apply Matrix.ext
  intro j l
  simp only [hwTwistLie, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change (1 + ε * (∑ i, (c i : S) * (Z i).trace)) * _ = _
  linear_combination (∑ i, (c i : S) * (Z i).trace) * hwLie e Z j l * hε

omit [Algebra ℚ S] in
private theorem conj_one_add_smul {m : ℕ} (a : GeneralLinearGroup (Fin m) S)
    (t : S) (B : Matrix (Fin m) (Fin m) S) :
    a.val * (1 + t • B) * a⁻¹.val = 1 + t • (a.val * B * a⁻¹.val) := by
  rw [Matrix.mul_add, Matrix.add_mul, mul_one, a.mul_inv,
    Matrix.mul_smul, Matrix.smul_mul]

/-- The differential intertwines conjugation with the action of the group model. -/
theorem hwTwistLie_conjugation (a : I → GeneralLinearGroup (Fin n) S)
    (Z : I → Matrix (Fin n) (Fin n) S) :
    hwTwistLie e c (fun i => (a i).val * Z i * (a i)⁻¹.val) =
      (hwTwist e c a).val * hwTwistLie e c Z * (hwTwist e c a)⁻¹.val := by
  let f : S →+* DualNumber S := (TrivSqZeroExt.inlAlgHom S S S).toRingHom
  let t : DualNumber S := DualNumber.eps
  have ht : t * t = 0 := DualNumber.eps_mul_eps
  let b := fun i => Matrix.GeneralLinearGroup.map f (a i)
  let W := fun i => (Z i).map f
  have hsq (i : I) : (t • W i) * (t • W i) = 0 := by
    apply Matrix.ext
    intro p q
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [mul_mul_mul_comm t (W i p k) t (W i k q), ht, zero_mul]
  let u : I → GeneralLinearGroup (Fin n) (DualNumber S) := fun i =>
    { val := 1 + t • W i
      inv := 1 - t • W i
      val_inv := by simp only [mul_sub, add_mul, one_mul, mul_one, hsq, add_zero,
        add_sub_cancel_right]
      inv_val := by simp only [sub_mul, mul_add, one_mul, mul_one, hsq, sub_zero,
        sub_add_cancel] }
  have hu : (hwTwist e c u).val = 1 + t • (hwTwistLie e c Z).map f := by
    rw [hwTwist_one_add_smul e c t ht W u (fun _ => rfl), hwTwistLie_map]
  let Y := fun i => (a i).val * Z i * (a i)⁻¹.val
  have hv (i : I) : ((b * u * b⁻¹) i).val = 1 + t • (Y i).map f := by
    change (b i).val * (1 + t • W i) * (b i)⁻¹.val = _
    rw [conj_one_add_smul]
    apply congrArg (fun M : Matrix (Fin n) (Fin n) (DualNumber S) => 1 + t • M)
    change ((a i).val.map f) * (Z i).map f * ((a i)⁻¹.val.map f) = _
    simp only [Y, Matrix.map_mul]
  have h := hwTwist_one_add_smul e c t ht _ _ hv
  rw [hwTwistLie_map, map_mul, map_mul, map_inv, hwTwist_map, Units.val_mul,
    Units.val_mul, hu, conj_one_add_smul] at h
  change 1 + t • ((hwTwist e c a).val.map f * (hwTwistLie e c Z).map f *
    (hwTwist e c a)⁻¹.val.map f) = 1 + t • (hwTwistLie e c Y).map f at h
  simp only [← Matrix.map_mul] at h
  have extract (B : Matrix (Fin (hwDim e)) (Fin (hwDim e)) S) (i j : Fin (hwDim e)) :
      ((1 + t • B.map f) i j).snd = B i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      TrivSqZeroExt.snd_add, DualNumber.snd_mul]
    have hzero : ((1 : Matrix (Fin (hwDim e)) (Fin (hwDim e)) (DualNumber S)) i j).snd =
        0 := by simp [Matrix.one_apply, apply_ite TrivSqZeroExt.snd]
    rw [hzero]
    change 0 + (0 * 0 + 1 * B i j) = B i j
    simp
  ext i j
  simpa only [extract] using congrArg (fun M => (M i j).snd) h.symm

/-- The upper triangular action on the highest weight vector, expressed using diagonal units. -/
theorem hwTwist_mulVec_hwVector (u : I → GeneralLinearGroup (Fin n) S)
    (hu : ∀ i, (u i).val.BlockTriangular id) (t : I → Fin n → Sˣ)
    (ht : ∀ i j, (u i).val j j = (t i j : S)) :
    (hwTwist e c u).val *ᵥ (fun j => algebraMap ℚ S (hwVector e j)) =
      (↑(∏ i, ∏ j, t i j ^ ((hwWeight e i j : ℤ) + c i)) : S) •
        fun j => algebraMap ℚ S (hwVector e j) := by
  have hd (i : I) : det (u i) = ∏ j, t i j := by
    apply Units.ext
    simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_of_isUpperTriangular (hu i),
      ht, Units.coe_prod]
  have h : (∏ i, ∏ j, t i j ^ ((hwWeight e i j : ℤ) + c i)) =
      detCharacter c u * (∏ i, ∏ j, t i j ^ hwWeight e i j) := by
    simp only [detCharacter, hd, ← Finset.prod_mul_distrib, ← Finset.prod_zpow]
    apply Finset.prod_congr rfl
    intro i _
    exact Finset.prod_congr rfl fun j _ => by rw [zpow_add, zpow_natCast, mul_comm]
  rw [hwTwist_apply, Matrix.smul_mulVec, hwEval_mulVec_hwVector e _ hu, smul_smul, h]
  simp only [ht, Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val]

end Ring

section Field

variable {L : Type*} [Field L] [CharZero L]

theorem hwVector_map_ne_zero : (fun j => algebraMap ℚ L (hwVector e j)) ≠ 0 := by
  intro h
  apply hwVector_ne_zero e
  funext j
  apply (algebraMap ℚ L).injective
  simpa only [Pi.zero_apply, map_zero] using congrFun h j

/-- The Lie action of upper triangular matrices on the highest weight vector. -/
theorem hwTwistLie_mulVec_hwVector (Z : I → Matrix (Fin n) (Fin n) L)
    (hZ : ∀ i, (Z i).BlockTriangular id) :
    hwTwistLie e c Z *ᵥ (fun j => algebraMap ℚ L (hwVector e j)) =
      (∑ i, ∑ j, (↑((hwWeight e i j : ℤ) + c i) : L) * Z i j j) •
        fun j => algebraMap ℚ L (hwVector e j) := by
  let v : Fin (hwDim e) → L := fun j => algebraMap ℚ L (hwVector e j)
  have hv : toPoly e L v = hwPoly L e := (hwPoly_eq_sum e).symm
  have h : hwLie e Z *ᵥ v = (∑ i, ∑ j, (hwWeight e i j : L) * Z i j j) • v := by
    apply toPoly_injective e L
    rw [← der_toPoly, map_smul, hv, der_hwPoly Z hZ]
  change hwTwistLie e c Z *ᵥ v = _
  rw [hwTwistLie, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h, ← add_smul]
  simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, ← Finset.sum_add_distrib,
    Int.cast_add, Int.cast_natCast, add_mul]
  rfl

/-- The determinant twist preserves irreducibility of the group action. -/
theorem hwTwist_irreducible (M : Submodule L (Fin (hwDim e) → L))
    (hM : ∀ g : I → GeneralLinearGroup (Fin n) L, ∀ w ∈ M, (hwTwist e c g).val *ᵥ w ∈ M) :
    M = ⊥ ∨ M = ⊤ := by
  apply hwEval_irreducible e M
  intro g hg w hw
  choose u hu using hg
  have hv := hM u w hw
  rw [hwTwist_apply, Matrix.smul_mulVec, show (fun i => (u i).val) = g from funext hu] at hv
  simpa only [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] using
    M.smul_mem ((detCharacter c u)⁻¹ : Lˣ).val hv

/-- The determinant twist preserves irreducibility of the Lie algebra action. -/
theorem hwTwistLie_irreducible (M : Submodule L (Fin (hwDim e) → L))
    (hM : ∀ (Z : I → Matrix (Fin n) (Fin n) L), ∀ w ∈ M, hwTwistLie e c Z *ᵥ w ∈ M) :
    M = ⊥ ∨ M = ⊤ := by
  apply hwLie_irreducible e L M
  intro Z w hw
  have h := hM Z w hw
  rw [hwTwistLie, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  simpa only [add_sub_cancel_right] using
    M.sub_mem h (M.smul_mem (∑ i, (c i : L) * (Z i).trace) hw)

end Field

end Langlands.Representation.GLHighestWeight
