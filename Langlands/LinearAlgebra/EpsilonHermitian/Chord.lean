import Langlands.LinearAlgebra.EpsilonHermitian.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # An elementary isometry along a difference of vectors of equal length -/

noncomputable section

namespace Langlands.EpsilonHermitianForm

variable {D : Type*} [DivisionRing D] {τ : _root_.RingInvo D} {ε : ℤˣ}
  {V : Type*} [AddCommGroup V] [Module D V] (h : EpsilonHermitianForm τ ε V)

/-- Projection coefficient along `v`, with kernel orthogonal to `v - w`, when the
pairing of `v` with `v - w` is nonzero. -/
def chordCoeff (v w : V) : V →ₗ[D] D where
  toFun x := h x (v - w) * (h v (v - w))⁻¹
  map_add' x y := by rw [h.map_add_left, add_mul]
  map_smul' a x := by simp only [h.map_smul_left, RingHom.id_apply, smul_eq_mul, mul_assoc]

/-- Subtract the projection coefficient times `v - w`. -/
def chordMap (v w : V) : V →ₗ[D] V := LinearMap.id - (h.chordCoeff v w).smulRight (v - w)

theorem chordMap_apply (v w x : V) :
    h.chordMap v w x = x - (h x (v - w) * (h v (v - w))⁻¹) • (v - w) := rfl

variable {h} {v w : V}

theorem chordMap_fixed {x : V} (hx : h x (v - w) = 0) : h.chordMap v w x = x := by
  rw [chordMap_apply, hx, zero_mul, zero_smul, sub_zero]

theorem chordMap_source (hp : h v (v - w) ≠ 0) : h.chordMap v w v = w := by
  rw [chordMap_apply, mul_inv_cancel₀ hp, one_smul, sub_sub_cancel]

theorem chord_reverse_ne (he : h v v = h w w) (hp : h v (v - w) ≠ 0) :
    h w (w - v) ≠ 0 := by
  rw [h.map_sub_right, ← he, ← h.map_sub_left]
  exact mt h.apply_eq_zero_comm.mp hp

private theorem chord_decomp (hp : h v (v - w) ≠ 0) (x : V) :
    ∃ (z : V) (a : D), h z (v - w) = 0 ∧ x = z + a • v := by
  refine ⟨x - h.chordCoeff v w x • v, h.chordCoeff v w x, ?_, (sub_add_cancel _ _).symm⟩
  rw [h.map_sub_left, h.map_smul_left]
  change h x (v - w) - h x (v - w) * (h v (v - w))⁻¹ * h v (v - w) = 0
  rw [mul_assoc, inv_mul_cancel₀ hp, mul_one, sub_self]

theorem chordMap_leftInverse (he : h v v = h w w) (hp : h v (v - w) ≠ 0) :
    Function.LeftInverse (h.chordMap w v) (h.chordMap v w) := by
  intro x
  obtain ⟨z, a, hz, rfl⟩ := chord_decomp hp x
  have hz' : h z (w - v) = 0 := by rw [← neg_sub, h.map_neg_right, hz, neg_zero]
  rw [map_add, map_smul, chordMap_fixed hz, chordMap_source hp, map_add, map_smul,
    chordMap_fixed hz', chordMap_source (chord_reverse_ne he hp)]

theorem chordMap_pair (he : h v v = h w w) (hp : h v (v - w) ≠ 0) (x y : V) :
    h (h.chordMap v w x) (h.chordMap v w y) = h x y := by
  obtain ⟨z, a, hz, rfl⟩ := chord_decomp hp x
  obtain ⟨t, b, ht, rfl⟩ := chord_decomp hp y
  have hzt := sub_eq_zero.mp ((h.map_sub_right z v w).symm.trans hz)
  have htt := sub_eq_zero.mp ((h.map_sub_left v w t).symm.trans (h.apply_eq_zero_comm.mp ht))
  simp only [map_add, map_smul, chordMap_fixed hz, chordMap_fixed ht, chordMap_source hp,
    h.map_add_left, h.map_add_right, h.map_smul_left, h.map_smul_right, hzt, htt, he]

/-- The isometry carrying `v` to `w` and fixing the orthogonal complement of
`v - w` pointwise. No anisotropy hypothesis on the difference is required. -/
def chord (he : h v v = h w w) (hp : h v (v - w) ≠ 0) : V ≃ₗ[D] V where
  toLinearMap := h.chordMap v w
  invFun := h.chordMap w v
  left_inv := chordMap_leftInverse he hp
  right_inv := chordMap_leftInverse he.symm (chord_reverse_ne he hp)

theorem chord_mem_isometryGroup (he : h v v = h w w) (hp : h v (v - w) ≠ 0) :
    chord he hp ∈ h.isometryGroup := chordMap_pair he hp

theorem chord_symm (he : h v v = h w w) (hp : h v (v - w) ≠ 0) :
    (chord he hp).symm = chord he.symm (chord_reverse_ne he hp) := rfl

theorem chord_apply (he : h v v = h w w) (hp : h v (v - w) ≠ 0) (x : V) :
    chord he hp x = x - (h x (v - w) * (h v (v - w))⁻¹) • (v - w) := rfl

@[simp] theorem chord_source (he : h v v = h w w) (hp : h v (v - w) ≠ 0) :
    chord he hp v = w := chordMap_source hp

theorem chord_fixed (he : h v v = h w w) (hp : h v (v - w) ≠ 0) {x : V}
    (hx : h x (v - w) = 0) : chord he hp x = x := chordMap_fixed hx

/-- A lattice criterion using the ratio of pairings itself. This allows a
common nonunit factor in the numerator and denominator. -/
theorem chordMap_mem {O : Subring D} {L : Submodule O V} {x : V}
    (hd : v - w ∈ L) (hx : x ∈ L) (hc : h x (v - w) * (h v (v - w))⁻¹ ∈ O) :
    h.chordMap v w x ∈ L :=
  L.sub_mem hx (L.smul_mem (⟨_, hc⟩ : O) hd)

theorem chord_mem_iff (he : h v v = h w w) (hp : h v (v - w) ≠ 0)
    {O : Subring D} {L : Submodule O V} (hd : v - w ∈ L)
    (hf : ∀ x ∈ L, h x (v - w) * (h v (v - w))⁻¹ ∈ O)
    (hr : ∀ x ∈ L, h x (w - v) * (h w (w - v))⁻¹ ∈ O) (x : V) :
    chord he hp x ∈ L ↔ x ∈ L := by
  refine ⟨fun hx => ?_, fun hx => chordMap_mem hd hx (hf x hx)⟩
  have hd' : w - v ∈ L := by rw [← neg_sub]; exact L.neg_mem hd
  have hx' : (chord he hp).symm (chord he hp x) ∈ L := chordMap_mem hd' hx (hr _ hx)
  rwa [LinearEquiv.symm_apply_apply] at hx'

section Matrix

open _root_.Matrix

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {σ : _root_.RingInvo F}
  {B : EpsilonHermitianForm σ ε (ι → F)} {u t : ι → F}

/-- The matrix of the isometry in standard coordinates, with explicit inverse. -/
def chordMatrix (he : B u u = B t t) (hp : B u (u - t) ≠ 0) :
    Matrix.GeneralLinearGroup ι F where
  val := LinearMap.toMatrix' (B.chordMap u t)
  inv := LinearMap.toMatrix' (B.chordMap t u)
  val_inv := by
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
      Matrix.one_mulVec]
    exact chordMap_leftInverse he.symm (chord_reverse_ne he hp) x
  inv_val := by
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
      Matrix.one_mulVec]
    exact chordMap_leftInverse he hp x

@[simp] theorem chordMatrix_mulVec (he : B u u = B t t) (hp : B u (u - t) ≠ 0) (x : ι → F) :
    (chordMatrix he hp).val *ᵥ x = chord he hp x :=
  LinearMap.toMatrix'_mulVec _ _

theorem chordMatrix_inv (he : B u u = B t t) (hp : B u (u - t) ≠ 0) :
    (chordMatrix he hp)⁻¹ = chordMatrix he.symm (chord_reverse_ne he hp) := rfl

theorem chordMatrix_det (he : B u u = B t t) (hp : B u (u - t) ≠ 0) :
    (chordMatrix he hp).val.det = 1 - B.chordCoeff u t (u - t) := by
  let f := B.chordCoeff u t
  let r := fun j => f (Pi.single j 1)
  have hrow (z : ι → F) : r ⬝ᵥ z = f z := by
    have hz : ∑ j, z j • Pi.single j (1 : F) = z := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [dotProduct_comm]
    simpa only [dotProduct, r, map_sum, map_smul, smul_eq_mul] using congrArg f hz
  have hm : (chordMatrix he hp).val =
      1 + replicateCol Unit (-(u - t)) * replicateRow Unit r := by
    rw [← vecMulVec_eq]
    change LinearMap.toMatrix' (B.chordMap u t) = _
    rw [chordMap, map_sub, LinearMap.toMatrix'_id]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, LinearMap.toMatrix'_apply,
      LinearMap.smulRight_apply, Pi.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.neg_apply,
      r, f, neg_mul, sub_eq_add_neg, mul_comm]
  rw [hm, det_one_add_replicateCol_mul_replicateRow, hrow, map_neg]
  exact (sub_eq_add_neg _ _).symm

/-- For symmetric forms this is a reflection of determinant `-1`. -/
theorem chordMatrix_det_of_symmetric (he : B u u = B t t) (hp : B u (u - t) ≠ 0)
    (hs : B u t = B t u) : (chordMatrix he hp).val.det = -1 := by
  rw [chordMatrix_det, map_sub]
  have hu : B.chordCoeff u t u = 1 := mul_inv_cancel₀ hp
  have ht : B.chordCoeff u t t = -1 := by
    have hh : B t (u - t) = -B u (u - t) := by
      rw [B.map_sub_right, B.map_sub_right, he, hs, neg_sub]
    change B t (u - t) * (B u (u - t))⁻¹ = -1
    rw [hh, neg_mul, mul_inv_cancel₀ hp]
  rw [hu, ht]
  ring

end Matrix

end Langlands.EpsilonHermitianForm
