import Langlands.Endoscopy.GenericIntertwining.OppositeRootMatrices
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.Analysis.Matrix.PosDef

/-! # Trace duality for matrix actions with monodromy -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open scoped Matrix ComplexOrder

universe u v w

namespace OppositeRoot

variable {n : ℕ} {Y : Type v} [AddCommGroup Y] [Module ℂ Y]
    {Z : Type w} [AddCommGroup Z] [Module ℂ Z]
    (R : Y →ₗ[ℂ] Mat n) (S : Z →ₗ[ℂ] Mat n)

private def pairing : Z →ₗ[ℂ] Module.Dual ℂ Y where
  toFun y := {
    toFun := fun x => (S y * R x).trace
    map_add' := by intros; rw [map_add, mul_add, Matrix.trace_add]
    map_smul' := by intros; simp only [map_smul, mul_smul_comm, Matrix.trace_smul, RingHom.id_apply] }
  map_add' := by
    intros
    apply LinearMap.ext
    intro x
    simp only [map_add, add_mul, Matrix.trace_add, LinearMap.add_apply]
    rfl
  map_smul' := by
    intros
    apply LinearMap.ext
    intro x
    simp only [map_smul, smul_mul_assoc, Matrix.trace_smul, LinearMap.smul_apply, RingHom.id_apply]
    rfl

private theorem perfect [FiniteDimensional ℂ Z] (hR : Function.Injective R)
    (hS : Function.Injective S) (hr : ∀ X, X ∈ LinearMap.range R ↔ Xᴴ ∈ LinearMap.range S) :
    (pairing R S).IsPerfPair := by
  apply LinearMap.IsPerfPair.of_injective
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    obtain ⟨x,hx⟩ := (hr (S y)ᴴ).mpr (by rw [Matrix.conjTranspose_conjTranspose]; exact ⟨y,rfl⟩)
    have he : (S y * R x).trace = 0 := LinearMap.congr_fun hy x
    rw [hx, Matrix.trace_mul_conjTranspose_self_eq_zero_iff] at he
    exact hS (he.trans (map_zero S).symm)
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨y,hy⟩ := (hr (R x)).mp ⟨x,rfl⟩
    have he : (S y * R x).trace = 0 := LinearMap.congr_fun hx y
    rw [hy, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at he
    exact hR (he.trans (map_zero R).symm)

private theorem invariant (U : (Mat n)ˣ) (b : Bool) (X Y : Mat n) :
    (act U b X * act U b Y).trace = (X * Y).trace := by
  have c (X Y : Mat n) :
      (U.val * X * (U⁻¹).val * (U.val * Y * (U⁻¹).val)).trace = (X * Y).trace := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (U.val * X), U.inv_mul, mul_one, mul_assoc U.val,
      Matrix.trace_units_conj]
  cases b
  · exact c X Y
  · change (U.val * -Xᵀ * (U⁻¹).val * (U.val * -Yᵀ * (U⁻¹).val)).trace = _
    rw [c, neg_mul_neg, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]

private theorem skew (N X Y : Mat n) :
    ((N * X - X * N) * Y).trace = -(X * (N * Y - Y * N)).trace := by
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_cycle N X Y, Matrix.trace_mul_cycle Y N X, mul_assoc, mul_assoc, neg_sub]

end OppositeRoot

open OppositeRoot

theorem oppositeRootMatrices : OppositeRootMatricesStatement.{u,v,w} := by
  intro G _ ν A B n R S hR hS hr hg hN
  let hp : (pairing R S).IsPerfPair := perfect R S hR hS hr
  have hw (g : G) (y : B) (x : A) :
      (S (B.representation g y) * R (A.representation g x)).trace = (S y * R x).trace := by
    obtain ⟨U,b,hx,hy⟩ := hg g
    rw [hx,hy,invariant]
  suffices Nonempty (WeilDeligneRepresentation.Equiv B A.dual) from
    this.map WeilDeligneRepresentation.Equiv.symm
  refine ⟨⟨Representation.Equiv.mk (pairing R S).toPerfPair ?_, ?_⟩⟩
  · intro g
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro x
    change (S (B.representation g y) * R x).trace = (S y * R (A.representation g⁻¹ x)).trace
    have hh := hw g y (A.representation g⁻¹ x)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hh
    exact hh
  · apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro x
    change (S (B.monodromy y) * R x).trace = -(S y * R (A.monodromy x)).trace
    obtain ⟨N,hx,hy⟩ := hN
    rw [hx,hy,skew]

end Langlands.Endoscopy.GenericIntertwining
