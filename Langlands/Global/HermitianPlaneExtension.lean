import Langlands.Global.HermitianTracePhase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-! # Nonzero levels in an orthogonal sum with a hyperbolic plane -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Langlands.Shimura
namespace Langlands.Global.WeilSiegel

variable {R D ι : Type*} [CommRing R] [Ring D] [Algebra R D] (σ : AlgebraInvolution R D)
local notation "V" => ((ι → D) × D × D)
local notation "W" => (Option ι → D)

/-- The diagonal pairing in the right module convention. -/
def diagonalPair [Fintype ι] (c : ι → D) (x y : ι → D) : D :=
  ∑ i, σ (x i) * c i * y i

/-- Orthogonal sum of the diagonal pairing and the hyperbolic plane. -/
def extendedFramePair [Fintype ι] (c : ι → D) (x y : V) : D :=
  diagonalPair σ c x.1 y.1 + (σ x.2.1 * y.2.2 + σ x.2.2 * y.2.1)

/-- A vector in the plane of level minus the trace of `b`. -/
def planeLevelVector (b : D) : V := (0, 1, -σ b)

variable (a : Dˣ) (b : D) (hb : b + σ b = a)

/-- Coordinate along the vector `(1,b)` in the hyperbolic plane. -/
def planeComponent (y z : D) : D := (↑a⁻¹ : D) * (σ b * y + z)

include hb in
theorem planeComponent_split (t r : D) :
    planeComponent σ a b (t + r) (b * t - σ b * r) = t := by
  have h : σ b * (t + r) + (b * t - σ b * r) = (a : D) * t := by
    rw [mul_add, ← hb, add_mul]
    abel
  rw [planeComponent, h, ← mul_assoc, a.inv_mul, one_mul]

include hb in
theorem planeComponent_recover (y z : D) :
    b * planeComponent σ a b y z - σ b * (y - planeComponent σ a b y z) = z := by
  have h : (a : D) * planeComponent σ a b y z = σ b * y + z := by
    rw [planeComponent, ← mul_assoc, a.mul_inv, one_mul]
  rw [← hb, add_mul] at h
  rw [mul_sub, sub_sub_eq_add_sub, h]
  abel

/-- Isomorphism from the diagonal extension and one more line to the
original diagonal space plus a hyperbolic plane. -/
def planeDecomposition (hb : b + σ b = a) : (W × D) ≃ₗ[R] V where
  toFun x := (fun i => x.1 (some i), x.1 none + x.2, b * x.1 none - σ b * x.2)
  invFun y := (fun i => i.elim (planeComponent σ a b y.2.1 y.2.2) y.1,
    y.2.1 - planeComponent σ a b y.2.1 y.2.2)
  left_inv x := by
    simp only [planeComponent_split σ a b hb, add_sub_cancel_left]
    congr 1
    funext i
    cases i <;> rfl
  right_inv y := by
    simp only [Option.elim_some, Option.elim_none,
      show ∀ u v : D, u + (v - u) = v by intros; abel, planeComponent_recover σ a b hb]
  map_add' x y := by
    ext <;> simp [mul_add] <;> abel
  map_smul' r x := by
    ext <;> simp [smul_add, smul_sub]

theorem plane_trace_half (ha : σ a = (a : D)) (s : R) (hs : s + s = 1) :
    s • (a : D) + σ (s • (a : D)) = (a : D) := by
  rw [σ.apply_smul, ha, ← add_smul, hs, one_smul]

theorem extendedFramePair_unique [Fintype ι] [Unique ι] (c : ι → D) (x y : V) :
    extendedFramePair σ c x y = framePair σ (c default)
      (x.1 default, x.2) (y.1 default, y.2) := by
  simp [extendedFramePair, diagonalPair, framePair]

include hb

theorem planeDecomposition_vector :
    planeDecomposition σ a b hb (0, 1) = (planeLevelVector σ b : V) := by
  simp [planeDecomposition, planeLevelVector]
  rfl

variable [Fintype ι] (c : ι → D)

theorem extendedFramePair_decomposition (x y : W × D) :
    extendedFramePair σ c (planeDecomposition σ a b hb x) (planeDecomposition σ a b hb y) =
    diagonalPair σ (fun i : Option ι => i.elim (a : D) c) x.1 y.1 - σ x.2 * a * y.2 := by
  simp only [extendedFramePair, planeDecomposition, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, diagonalPair, Fintype.sum_option, Option.elim_none, Option.elim_some,
    σ.apply_add, σ.linear.map_sub, σ.apply_mul, σ.apply_apply]
  rw [← hb]
  simp only [mul_sub, sub_mul, add_mul, mul_add, mul_assoc]
  abel

theorem extendedFramePair_vector (y : W × D) :
    extendedFramePair σ c (planeLevelVector σ b) (planeDecomposition σ a b hb y) =
      -((a : D) * y.2) := by
  rw [← planeDecomposition_vector σ a b hb, extendedFramePair_decomposition]
  simp [diagonalPair]

theorem extendedFramePair_self_vector :
    extendedFramePair σ c (planeLevelVector σ b) (planeLevelVector σ b) = -(a : D) := by
  rw [← planeDecomposition_vector σ a b hb, extendedFramePair_decomposition]
  simp [diagonalPair]

theorem extendedFramePair_orthogonal_iff (x : V) :
    extendedFramePair σ c (planeLevelVector σ b) x = 0 ↔
    ∃ w : W, planeDecomposition σ a b hb (w, 0) = x := by
  obtain ⟨⟨w,r⟩,rfl⟩ := (planeDecomposition σ a b hb).surjective x
  rw [extendedFramePair_vector, neg_eq_zero, ← mul_zero (a : D), a.isUnit.mul_right_inj]
  simp [eq_comm]

end Langlands.Global.WeilSiegel
