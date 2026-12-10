import Langlands.LinearAlgebra.WeightedBasisFiltration
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.NoncommRing

/-!
# The big cell for a basis with real weights

Let `b` be a finite basis of `V` with real weights `w`. An endomorphism `T` of `V` is in the big
cell when, for every weight `c = w k`, its compression `compression b w T c` to the vectors of
weight `≥ c` (extended by the identity on the vectors of weight `< c`) is invertible. Then
`bigCellUpper b w T` is an upper endomorphism (`isUpper_bigCellUpper`), and
`T * bigCellUpper b w T` is lower unipotent: it is upper for the weights `-w` and its
block-diagonal part is `1` (`isUpper_neg_mul_bigCellUpper`, `gr_mul_bigCellUpper`). For a unit
`T` this gives the factorization `T = ℓ p` with `ℓ` lower unipotent and `p` an upper unit, the
inverse of `bigCellUpper b w T`. The block-diagonal part of `p` is `bigCellLevi b w T`.

The condition is the nonvanishing of `bigCellDet b w T`, a product of determinants
(`forall_isUnit_compression_iff`). An invertible endomorphism preserving every weight lies in
the big cell, and then `bigCellLevi b w T = T` (`bigCellLevi_of_isWeightZero`).
-/

noncomputable section

set_option autoImplicit false

open Module

namespace Langlands.LinearAlgebra.WeightedBasis

open scoped Classical

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
  (b : Basis ι K V) (w : ι → ℝ)

/-- The projection onto the vectors of weight `≥ c`. -/
abbrev projGe (c : ℝ) : Module.End K V := proj b fun i => c ≤ w i

/-- The compression of `T` to the vectors of weight `≥ c`, extended by the identity on the
vectors of weight `< c`: `P T P + (1 - P)` with `P = projGe b w c`. -/
def compression (T : Module.End K V) (c : ℝ) : Module.End K V :=
  projGe b w c * T * projGe b w c + (1 - projGe b w c)

/-- The upper factor of the big-cell decomposition: on `b k` it is the inverse of the compression
of `T` at the weight `w k`. -/
def bigCellUpper (T : Module.End K V) : Module.End K V :=
  ∑ k, Ring.inverse (compression b w T (w k)) * coordEnd b k

/-- The block-diagonal part of the inverse of `bigCellUpper b w T`. -/
def bigCellLevi (T : Module.End K V) : Module.End K V :=
  gr b w (Ring.inverse (bigCellUpper b w T))

/-- The product of the determinants of the compressions of `T` at the weights `w k`. -/
def bigCellDet (T : Module.End K V) : K :=
  ∏ k, LinearMap.det (compression b w T (w k))

theorem forall_isUnit_compression_iff (T : Module.End K V) :
    (∀ k, IsUnit (compression b w T (w k))) ↔ bigCellDet b w T ≠ 0 := by
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  rw [bigCellDet, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, ne_eq, LinearMap.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

theorem bigCellUpper_basis (T : Module.End K V) (k : ι) :
    bigCellUpper b w T (b k) = Ring.inverse (compression b w T (w k)) (b k) := by
  simp only [bigCellUpper, LinearMap.sum_apply, Module.End.mul_apply, coordEnd_apply,
    Basis.repr_self, Finsupp.single_apply, map_smul]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left rfl, one_smul]
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem projGe_mul_projGe (c : ℝ) : projGe b w c * projGe b w c = projGe b w c :=
  proj_idem b _

theorem one_sub_projGe_mul_compression (T : Module.End K V) (c : ℝ) :
    (1 - projGe b w c) * compression b w T c = 1 - projGe b w c := by
  have h := projGe_mul_projGe b w c
  rw [compression]
  set P := projGe b w c
  have hP2 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, h, sub_self]
  have hP3 : (1 - P) * (1 - P) = 1 - P := by rw [mul_sub, mul_one, hP2, sub_zero]
  rw [mul_add, ← mul_assoc, ← mul_assoc, hP2, zero_mul, zero_mul, zero_add, hP3]

theorem projGe_mul_compression (T : Module.End K V) (c : ℝ) :
    projGe b w c * compression b w T c = projGe b w c * T * projGe b w c := by
  have h := projGe_mul_projGe b w c
  rw [compression]
  set P := projGe b w c
  have hP1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rw [mul_add, hP1, add_zero, ← mul_assoc, ← mul_assoc, h]

/-- The column `v = (compression T c)⁻¹ (b k)`, `c = w k`, has weight `≥ w k`, and the weight
`≥ w k` part of `T v` is `b k`. -/
theorem compression_inverse_basis (T : Module.End K V) (k : ι)
    (hK : IsUnit (compression b w T (w k))) :
    Ring.inverse (compression b w T (w k)) (b k) ∈ Fge b w (w k) ∧
      projGe b w (w k) (T (Ring.inverse (compression b w T (w k)) (b k))) = b k := by
  set C := compression b w T (w k)
  set P := projGe b w (w k)
  set v := Ring.inverse C (b k)
  have hCv : C v = b k := by
    change (C * Ring.inverse C) (b k) = b k
    rw [Ring.mul_inverse_cancel C hK, Module.End.one_apply]
  have hPk : P (b k) = b k := proj_eq_self b (basis_mem_supp b (le_refl (w k)))
  have h1 : (1 - P) v = 0 := by
    have := congrArg (fun f : Module.End K V => f v) (one_sub_projGe_mul_compression b w T (w k))
    simp only [Module.End.mul_apply] at this
    rw [← this, hCv, LinearMap.sub_apply, Module.End.one_apply, hPk, sub_self]
  have hv : P v = v := by
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h1
    exact h1.symm
  refine ⟨hv ▸ proj_mem_supp b _ v, ?_⟩
  have := congrArg (fun f : Module.End K V => f v) (projGe_mul_compression b w T (w k))
  simp only [Module.End.mul_apply] at this
  rw [hv, hCv, hPk] at this
  exact this.symm

variable {b w}

theorem isUpper_bigCellUpper {T : Module.End K V} (hK : ∀ k, IsUnit (compression b w T (w k))) :
    IsUpper b w (bigCellUpper b w T) := fun k => by
  rw [bigCellUpper_basis]
  exact (compression_inverse_basis b w T k (hK k)).1

/-- The `k`-th column of `T * bigCellUpper b w T` is `b k` plus vectors of weight `< w k`. -/
theorem mul_bigCellUpper_basis {T : Module.End K V} (hK : ∀ k, IsUnit (compression b w T (w k)))
    (k i : ι) (hi : w k ≤ w i) :
    b.repr ((T * bigCellUpper b w T) (b k)) i = b.repr (b k) i := by
  have h := (compression_inverse_basis b w T k (hK k)).2
  rw [Module.End.mul_apply, bigCellUpper_basis]
  have := congrArg (fun x => b.repr x i) h
  simp only [repr_proj, ite_eq_left hi] at this
  exact this

theorem isUpper_neg_mul_bigCellUpper {T : Module.End K V}
    (hK : ∀ k, IsUnit (compression b w T (w k))) :
    IsUpper b (-w) (T * bigCellUpper b w T) := by
  rw [isUpper_neg_iff]
  intro k i hi
  rw [mul_bigCellUpper_basis hK k i (le_of_lt (not_le.mp hi)), Basis.repr_self,
    Finsupp.single_apply, ite_eq_right]
  rintro rfl
  exact hi (le_refl _)

theorem gr_mul_bigCellUpper {T : Module.End K V} (hK : ∀ k, IsUnit (compression b w T (w k))) :
    gr b w (T * bigCellUpper b w T) = 1 := by
  apply b.ext
  intro k
  rw [gr_basis, Module.End.one_apply]
  apply b.repr.injective
  ext i
  rw [repr_proj]
  split_ifs with h
  · exact mul_bigCellUpper_basis hK k i (le_of_eq h.symm)
  · rw [Basis.repr_self, Finsupp.single_apply, ite_eq_right]
    rintro rfl
    exact h rfl

/-- A lower unipotent endomorphism (upper for `-w` with block-diagonal part `1`) is a unit. -/
theorem isUnit_of_lowerUnipotent {L : Module.End K V} (hL : IsUpper b (-w) L)
    (hgr : gr b w L = 1) : IsUnit L := by
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  rw [LinearMap.isUnit_iff_isUnit_det, ← hL.det_gr, gr_neg, hgr, map_one]
  exact isUnit_one

theorem isUnit_bigCellUpper {T : Module.End K V} (hT : IsUnit T)
    (hK : ∀ k, IsUnit (compression b w T (w k))) : IsUnit (bigCellUpper b w T) := by
  have hL := isUnit_of_lowerUnipotent (isUpper_neg_mul_bigCellUpper hK) (gr_mul_bigCellUpper hK)
  have : bigCellUpper b w T = Ring.inverse T * (T * bigCellUpper b w T) := by
    rw [← mul_assoc, Ring.inverse_mul_cancel T hT, one_mul]
  rw [this]
  exact (hT.ringInverse).mul hL

/-- **The big-cell factorization**: for a unit `T` in the big cell, `T = ℓ p` where
`ℓ = T * bigCellUpper b w T` is lower unipotent and `p = (bigCellUpper b w T)⁻¹` is an upper
unit; `bigCellLevi b w T` is the block-diagonal part of `p`. -/
theorem bigCell_factorization {T : Module.End K V} (hT : IsUnit T)
    (hK : ∀ k, IsUnit (compression b w T (w k))) :
    T = (T * bigCellUpper b w T) * Ring.inverse (bigCellUpper b w T) ∧
      IsUpper b w (Ring.inverse (bigCellUpper b w T)) ∧
      IsUnit (Ring.inverse (bigCellUpper b w T)) := by
  have hU := isUnit_bigCellUpper hT hK
  refine ⟨by rw [mul_assoc, Ring.mul_inverse_cancel _ hU, mul_one], ?_, hU.ringInverse⟩
  obtain ⟨u, hu⟩ := hU
  have hup : IsUpper b w (u : Module.End K V) := hu ▸ isUpper_bigCellUpper hK
  rw [← hu, Ring.inverse_unit]
  exact hup.inv

/-! ## Weight-preserving endomorphisms -/

variable (b w) in
/-- `T` preserves weights: `T (b j)` has weight `w j`. -/
def IsWeightZero (T : Module.End K V) : Prop :=
  ∀ j, T (b j) ∈ Wt b w (w j)

omit [Fintype ι] in
theorem IsWeightZero.isUpper {T : Module.End K V} (hT : IsWeightZero b w T) : IsUpper b w T :=
  fun j => supp_mono b (fun _ hi => le_of_eq hi.symm) (hT j)

omit [Fintype ι] in
theorem IsWeightZero.isUpper_neg {T : Module.End K V} (hT : IsWeightZero b w T) :
    IsUpper b (-w) T :=
  (isUpper_neg_iff b w T).mpr fun j => supp_mono b (fun _ hi => le_of_eq hi) (hT j)

theorem IsWeightZero.gr_eq {T : Module.End K V} (hT : IsWeightZero b w T) : gr b w T = T := by
  apply b.ext
  intro j
  rw [gr_basis]
  exact projEq_eq_self b w (hT j)

theorem IsWeightZero.mul_proj_comm {T : Module.End K V} (hT : IsWeightZero b w T) (q : ℝ → Prop) :
    T * proj b (fun i => q (w i)) = proj b (fun i => q (w i)) * T := by
  apply b.ext
  intro j
  rw [Module.End.mul_apply, Module.End.mul_apply, proj_basis]
  have hj := hT j
  by_cases h : q (w j)
  · rw [ite_eq_left h]
    refine (proj_eq_self b (supp_mono b (fun i hi => ?_) hj)).symm
    show q (w i)
    rw [hi]
    exact h
  · rw [ite_eq_right h, map_zero]
    refine (proj_eq_zero b (fun i hi hq => h ?_) hj).symm
    have hq' : q (w i) := hq
    rwa [hi] at hq'

theorem IsWeightZero.inv {T : (Module.End K V)ˣ} (hT : IsWeightZero b w (T : Module.End K V)) :
    IsWeightZero b w (↑T⁻¹ : Module.End K V) := by
  intro j i hi
  rcases lt_or_gt_of_ne hi with h | h
  · exact hT.isUpper.inv j i (not_le.mpr h)
  · exact (isUpper_neg_iff b w _).mp hT.isUpper_neg.inv j i (not_le.mpr h)

omit [Fintype ι] in
/-- In a ring, if `P` is idempotent, `X` commutes with `P` and `X Y = 1`, then
`(P X + (1 - P)) (P Y + (1 - P)) = 1`. -/
theorem idempotent_mul_add_one_sub {R : Type*} [Ring R] {P X Y : R} (hP : P * P = P)
    (hXP : X * P = P * X) (hXY : X * Y = 1) :
    (P * X + (1 - P)) * (P * Y + (1 - P)) = 1 := by
  have h2 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have e : (P * X + (1 - P)) * (P * Y + (1 - P)) =
      P * (X * P) * Y + (P * X - P * (X * P)) + (1 - P) * P * Y + (1 - P - P + P * P) := by
    noncomm_ring
  rw [e, hXP, ← mul_assoc P P X, hP, sub_self, h2, zero_mul, add_zero, add_zero, mul_assoc, hXY,
    mul_one]
  abel

/-- A weight-preserving unit lies in the big cell, and its upper factor is its inverse. -/
theorem IsWeightZero.bigCell {T : (Module.End K V)ˣ} (hT : IsWeightZero b w (T : Module.End K V)) :
    (∀ k, IsUnit (compression b w (T : Module.End K V) (w k))) ∧
      bigCellUpper b w (T : Module.End K V) = (↑T⁻¹ : Module.End K V) := by
  have hTi := hT.inv
  have hcomp : ∀ c : ℝ, compression b w (T : Module.End K V) c =
      projGe b w c * T + (1 - projGe b w c) := by
    intro c
    have h1 : (T : Module.End K V) * projGe b w c = projGe b w c * T :=
      hT.mul_proj_comm (fun x => c ≤ x)
    rw [compression, mul_assoc, h1, ← mul_assoc, projGe_mul_projGe]
  let U : ℝ → (Module.End K V)ˣ := fun c =>
    { val := projGe b w c * T + (1 - projGe b w c)
      inv := projGe b w c * ↑T⁻¹ + (1 - projGe b w c)
      val_inv := idempotent_mul_add_one_sub (projGe_mul_projGe b w c)
        (hT.mul_proj_comm (fun x => c ≤ x)) T.mul_inv
      inv_val := idempotent_mul_add_one_sub (projGe_mul_projGe b w c)
        (hTi.mul_proj_comm (fun x => c ≤ x)) T.inv_mul }
  have hU : ∀ c : ℝ, compression b w (T : Module.End K V) c = (U c : Module.End K V) := hcomp
  refine ⟨fun k => hU (w k) ▸ (U (w k)).isUnit, ?_⟩
  apply b.ext
  intro k
  rw [bigCellUpper_basis, hU, Ring.inverse_unit]
  change (projGe b w (w k) * ↑T⁻¹ + (1 - projGe b w (w k))) (b k) = _
  rw [LinearMap.add_apply, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
    proj_eq_self b (basis_mem_supp b (le_refl (w k))), sub_self, add_zero]
  exact proj_eq_self b (supp_mono b (fun _ hi => le_of_eq hi.symm) (hTi k))

theorem IsWeightZero.bigCellLevi {T : (Module.End K V)ˣ}
    (hT : IsWeightZero b w (T : Module.End K V)) :
    bigCellLevi b w (T : Module.End K V) = T := by
  rw [WeightedBasis.bigCellLevi, hT.bigCell.2, Ring.inverse_unit, inv_inv]
  exact hT.gr_eq

end Langlands.LinearAlgebra.WeightedBasis
