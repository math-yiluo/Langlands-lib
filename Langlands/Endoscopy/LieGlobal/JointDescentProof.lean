import Langlands.Endoscopy.LieGlobal.JointDescent
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Torus.CocharacterDatum

/-! # Comparing fixed points in the two orbits -/

noncomputable section

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] {B : Type u} [CommRing B] [Algebra k B]

theorem SameStabilizer.eq_iff {X : Additive (lieKernel G B)} {t : Lie.AffinePoints G B}
    (hs : SameStabilizer X t) (g h : Lie.AffinePoints G B) :
    adjoint G B g X = adjoint G B h X ↔ g * t * g⁻¹ = h * t * h⁻¹ := by
  have e : adjoint G B g X = adjoint G B h X ↔ adjoint G B (h⁻¹ * g) X = X := by
    constructor
    · intro a
      rw [map_mul, Module.End.mul_apply, a, ← Module.End.mul_apply, ← map_mul,
        inv_mul_cancel, map_one, Module.End.one_apply]
    · intro a
      have b := congrArg (adjoint G B h) a
      rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at b
  rw [e, hs]
  constructor
  · intro a
    have b := congrArg (fun z => h * z * h⁻¹) a
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
      using b
  · intro a
    have b := congrArg (fun z => h⁻¹ * z * h) a
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      using b

variable {A : Type u} [CommRing A] [Algebra k A] {I : Type u}
  (f : A →ₐ[k] B) (σ : I → B →ₐ[k] B)
  (hfix : ∀ b : B, b ∈ Set.range f ↔ ∀ i, σ i b = b)

include hfix in
private theorem fixed_group (hf : Function.Injective f) (t : Lie.AffinePoints G B) :
    t ∈ Set.range (Lie.affineMap G f) ↔ ∀ i, Lie.affineMap G (σ i) t = t := by
  constructor
  · rintro ⟨y, rfl⟩ i
    have hi : (σ i).comp f = f := AlgHom.ext fun a => (hfix _).mp ⟨a, rfl⟩ i
    rw [← Lie.affineMap_comp, hi]
  · intro h
    refine CocharacterDatum.exists_affineMap_eq f hf t fun c => (hfix _).mpr fun i => ?_
    have hc := congrArg (fun p => (CocharacterDatum.coord p).hom c) (h i)
    rw [CocharacterDatum.coord_affineMap] at hc
    exact hc

include hfix in
private theorem fixed_lie [LocallyOfFiniteType G.X.hom] (X : Additive (lieKernel G B)) :
    X ∈ Set.range (lieKernelMapLinear G f) ↔ ∀ i, lieKernelMapLinear G (σ i) X = X := by
  let c := Lie.finiteCoordinates G
  let eA := c.equiv (CommAlgCat.of k A)
  let eB := c.equiv (CommAlgCat.of k B)
  have n (Y : Additive (lieKernel G A)) :
      eB (lieKernelMapLinear G f Y) = fun j => f (eA Y j) :=
    c.naturality (CommAlgCat.ofHom f) Y
  have m (i : I) (Y : Additive (lieKernel G B)) :
      eB (lieKernelMapLinear G (σ i) Y) = fun j => σ i (eB Y j) :=
    c.naturality (CommAlgCat.ofHom (σ i)) Y
  constructor
  · rintro ⟨Y, rfl⟩ i
    apply eB.injective
    rw [m, n]
    funext j
    exact (hfix _).mp ⟨eA Y j, rfl⟩ i
  · intro h
    have hc (j) : eB X j ∈ Set.range f := by
      apply (hfix _).mpr
      intro i
      exact congrFun ((m i X).symm.trans (congrArg eB (h i))) j
    refine ⟨eA.symm (fun j => (hc j).choose), eB.injective ?_⟩
    rw [n, LinearEquiv.apply_symm_apply]
    exact funext fun j => (hc j).choose_spec

theorem jointDescent : JointDescentStatement.{u} := by
  intro k _ G _ _ B _ _ X t hs
  refine ⟨hs.eq_iff, ?_⟩
  intro A _ _ f hf I σ hfix hpair g
  rw [fixed_lie f σ hfix, fixed_group f σ hfix hf]
  apply forall_congr'
  intro i
  obtain ⟨h, hX, ht⟩ := hpair i
  rw [adjoint_naturality, hX, ← Module.End.mul_apply, ← map_mul, hs.eq_iff,
    map_mul, map_mul, map_inv, ht]
  simp only [mul_inv_rev, mul_assoc]

end Langlands.Endoscopy.LieGlobal
