import Langlands.Global.HermitianPlaneStabilizer
import Langlands.Global.SimilitudeDiagonalAdjoint
import Langlands.Shimura.Unitary.Similitude

/-! # Diagonal matrix charts for unitary groups -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Matrix
namespace Langlands.Global.WeilSiegel

variable {R B D ι : Type} [CommRing R] [Ring B] [Ring D] [Algebra R B] [Algebra R D]
    [Fintype ι] [DecidableEq ι] (θ : AlgebraInvolution R D) (c : ι → D)
local notation "V" => (ι → D)
local notation "M" => Matrix ι ι D

theorem diagonalPair_dotProduct (x y : V) :
    diagonalPair θ c x y = (θ.linear ∘ x) ⬝ᵥ (Matrix.diagonal c *ᵥ y) := by
  simp [diagonalPair, dotProduct, mulVec_diagonal, mul_assoc]

omit [DecidableEq ι] in
theorem diagonalPair_right (x y : V) (t : D) :
    diagonalPair θ c x (fun i => y i * t) = diagonalPair θ c x y * t := by
  simp only [diagonalPair, Finset.sum_mul, mul_assoc]

omit [DecidableEq ι] in
theorem diagonalIsometry_right (hc : ∀ i, IsUnit (c i))
    (g : pairingIsometries R (diagonalPair θ c)) (x : V) (t : D) :
    g.val (fun i => x i * t) = fun i => g.val x i * t := by
  apply diagonalPair_separates θ c hc
  intro z
  obtain ⟨y,rfl⟩ := g.val.surjective z
  rw [g.property, diagonalPair_right, diagonalPair_right, g.property]

/-- A base-linear isometry of a nonsingular diagonal pairing is a matrix
operator on the right module, with columns the images of the coordinate vectors. -/
theorem exists_matrix_diagonalIsometry (hc : ∀ i, IsUnit (c i))
    (g : pairingIsometries R (diagonalPair θ c)) :
    ∃ A : M, ∀ x, A *ᵥ x = g.val x := by
  let u : ι → V := fun j i => if i = j then 1 else 0
  refine ⟨Matrix.of fun i j => g.val (u j) i,?_⟩
  intro x
  have hx : (∑ j, fun i => u j i * x j) = x := by
    ext i
    simp [Finset.sum_apply, u, ite_mul]
  have h := congrArg g.val hx
  rw [map_sum] at h
  simp_rw [diagonalIsometry_right θ c hc g] at h
  ext i
  simpa only [mulVec, dotProduct, of_apply, Finset.sum_apply] using congrFun h i

/-- An invertible diagonal Gram matrix expressing the adjoint relation in
a fixed algebra chart. -/
structure IsDiagonalChart (τ : AlgebraInvolution R B) (θ : AlgebraInvolution R D)
    (e : B ≃ₐ[R] Matrix ι ι D) (c : ι → D) : Prop where
  units : ∀ i, IsUnit (c i)
  adjoint : ∀ x, θ.matrixStar ι (e x) * Matrix.diagonal c = Matrix.diagonal c * e (τ x)

namespace IsDiagonalChart
variable {θ c} {τ : AlgebraInvolution R B} {e : B ≃ₐ[R] Matrix ι ι D}
    (h : IsDiagonalChart τ θ e c)

include h in
theorem pair_adjoint (x : B) (v w : V) :
    diagonalPair θ c (e x *ᵥ v) w = diagonalPair θ c v (e (τ x) *ᵥ w) := by
  have he : θ.linear ∘ (e x *ᵥ v) = (θ.linear ∘ v) ᵥ* θ.matrixStar ι (e x) := by
    funext i
    simp only [Function.comp_apply, mulVec, vecMul, dotProduct, map_sum, θ.apply_mul,
      matrixStar_apply]
  rw [diagonalPair_dotProduct, diagonalPair_dotProduct, he, ← dotProduct_mulVec,
    mulVec_mulVec, h.adjoint, mulVec_mulVec]

include h in
theorem isometry_iff (x : B) :
    (∀ v w, diagonalPair θ c (e x *ᵥ v) (e x *ᵥ w) = diagonalPair θ c v w) ↔
      τ x * x = 1 := by
  constructor
  · intro hi
    apply e.injective
    rw [_root_.map_mul, _root_.map_one, ext_iff_mulVec]
    intro w
    rw [← mulVec_mulVec, one_mulVec]
    apply diagonalPair_separates θ c h.units
    intro v
    rw [← h.pair_adjoint]
    exact hi v w
  · intro hx v w
    rw [h.pair_adjoint, mulVec_mulVec, ← _root_.map_mul, hx, _root_.map_one, one_mulVec]

/-- Matrix action of a unitary element. -/
def action (h : IsDiagonalChart τ θ e c) :
    τ.unitary →* pairingIsometries R (diagonalPair θ c) where
  toFun g := by
    let f : V ≃ₗ[R] V :=
      { toFun := (e g.val.val).mulVec
        invFun := (e (↑g.val⁻¹ : B)).mulVec
        left_inv := by intro x; rw [mulVec_mulVec, ← _root_.map_mul, g.val.inv_mul, _root_.map_one, one_mulVec]
        right_inv := by intro x; rw [mulVec_mulVec, ← _root_.map_mul, g.val.mul_inv, _root_.map_one, one_mulVec]
        map_add' := mulVec_add _
        map_smul' := mulVec_smul _ }
    refine ⟨f,(h.isometry_iff g.val.val).mpr ?_⟩
    have hg := (τ.mem_unitary_iff g.val).mp g.property
    apply g.val.isUnit.mul_left_cancel
    rw [← mul_assoc, hg, one_mul, mul_one]
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro w
    change e 1 *ᵥ w = w
    rw [_root_.map_one, one_mulVec]
  map_mul' x y := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro w
    change e (x.val.val * y.val.val) *ᵥ w = e x.val.val *ᵥ e y.val.val *ᵥ w
    rw [_root_.map_mul, mulVec_mulVec]

@[simp] theorem action_apply (g : τ.unitary) (x : V) :
    (h.action g).val x = e g.val.val *ᵥ x := rfl

theorem action_bijective : Function.Bijective h.action := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply Units.ext
    apply e.injective
    apply Matrix.mulVec_injective
    funext v
    exact congrArg (fun g : pairingIsometries R (diagonalPair θ c) => g.val v) hxy
  · intro g
    obtain ⟨A,hA⟩ := exists_matrix_diagonalIsometry θ c h.units g
    obtain ⟨x,rfl⟩ := e.surjective A
    have hx : τ x * x = 1 := by
      apply (h.isometry_iff x).mp
      intro v w
      rw [hA,hA]
      exact g.property v w
    have hy : x * τ x = 1 := by
      apply e.injective
      rw [ext_iff_mulVec]
      intro v
      obtain ⟨w,rfl⟩ := g.val.surjective v
      rw [← hA, mulVec_mulVec, ← _root_.map_mul, mul_assoc, hx, mul_one, _root_.map_one, one_mulVec]
    let u : Bˣ := ⟨x,τ x,hy,hx⟩
    refine ⟨⟨u,(τ.mem_unitary_iff u).mpr hy⟩,?_⟩
    apply Subtype.ext
    apply LinearEquiv.ext
    exact hA

/-- The unitary group in a diagonal chart acts as the full group of
base-linear isometries of the corresponding pairing. -/
def isometryEquiv (h : IsDiagonalChart τ θ e c) :
    τ.unitary ≃* pairingIsometries R (diagonalPair θ c) :=
  MulEquiv.ofBijective h.action h.action_bijective

@[simp] theorem isometryEquiv_apply (g : τ.unitary) (x : V) :
    (h.isometryEquiv g).val x = e g.val.val *ᵥ x := rfl

end IsDiagonalChart

theorem isDiagonalChart_of_matrixAdjoint {A K : Type} [Ring A] [Algebra ℚ A]
    [DivisionRing K] [Algebra ℚ K] {τ : AlgebraInvolution ℚ A} {σ : AlgebraInvolution ℚ K}
    {e : A ≃ₐ[ℚ] Matrix ι ι K} {d : ι → Kˣ}
    (h : IsMatrixAdjoint τ σ e (diagonalGramUnit d)) :
    IsDiagonalChart τ σ e (fun i => (d i : K)) :=
  ⟨fun i => (d i).isUnit,h.adjoint⟩

end Langlands.Global.WeilSiegel
