import Langlands.Ngo.ToralStabilizerCoordinates
import Langlands.GroupScheme.Rational.CharacterLatticeProof
import Langlands.GroupScheme.Rational.CoordinateSemigroupReduction

/-! # The conjugate torus commutes with the torus -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.GroupScheme.CoordinateWeights
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace Langlands.Ngo.ToralStabilizer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) {A B : Type u}
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {ξ : lieKernel p.torus.toGrp A} {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}
    {g : Lie.AffinePoints G A}

local notation "T" => p.torus.toGrp
local notation "iT" => p.inclusion.hom.hom

theorem tangent_map (hx : IsToralTangent ξ x) (f : A →ₐ[k] B) :
    IsToralTangent (lieKernelMap T f ξ) (f.comp x) := by
  intro χ
  rw [AlgHom.comp_apply, hx, lieKernelMap_val, characterValue_affineMap]
  rfl

theorem fixed_map (hg : adjoint G A g (toralVector p ξ) = toralVector p ξ)
    (f : A →ₐ[k] B) :
    adjoint G B (Lie.affineMap G f g) (toralVector p (lieKernelMap T f ξ)) =
      toralVector p (lieKernelMap T f ξ) := by
  have hm : lieKernelMapLinear G f (toralVector p ξ) =
      toralVector p (lieKernelMap T f ξ) :=
    congrArg Additive.ofMul (lieKernelMap_target p.inclusion f ξ)
  rw [← hm, ← adjoint_naturality, hg]

theorem fixed_inv (hg : adjoint G A g (toralVector p ξ) = toralVector p ξ) :
    adjoint G A g⁻¹ (toralVector p ξ) = toralVector p ξ := by
  simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply] using (congrArg (adjoint G A g⁻¹) hg).symm

theorem fixed_conj (hg : adjoint G A g (toralVector p ξ) = toralVector p ξ)
    (t : Lie.AffinePoints T A) :
    adjoint G A (g * (t ≫ iT) * g⁻¹) (toralVector p ξ) = toralVector p ξ := by
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    fixed_inv p hg, toralVector_fixed, hg]

private theorem reduction (f : A →ₐ[k] B) (h : Lie.affineMap G f g = 1)
    (z : CharacterUnits.Coord G) (hz : z ∈ augmentationIdeal G) :
    f (Lie.pointCoordinates G g z) = 0 := by
  change Lie.coordinateOrigin G z = 0 at hz
  rw [← AlgHom.comp_apply, ← Lie.pointCoordinates_naturality G f g, h, Lie.pointCoordinates_one,
    AlgHom.comp_apply, hz, map_zero]

/-- A stabilizer point specializing to the identity commutes with the torus
if the powers of the specialization ideal separate elements. -/
theorem commute_of_reduces (hx : IsToralTangent ξ x)
    (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    (hg : adjoint G A g (toralVector p ξ) = toralVector p ξ)
    (f : A →ₐ[k] B) (h : Lie.affineMap G f g = 1)
    (hs : ∀ z : A, (∀ n : ℕ, z ∈ (RingHom.ker f.toRingHom) ^ n) → z = 0)
    (s : Lie.AffinePoints T A) : Commute (s ≫ iT) g := by
  let a := AutomorphicAction.conjugation p.inclusion
  have ha : Lie.affineMap G f (a.act s g) = 1 := by
    dsimp only [a]
    rw [AutomorphicAction.conjugation_act, map_mul, map_mul,
      map_inv, h, mul_one, mul_inv_cancel]
  have he : a.act s g = g := by
    apply (Lie.pointCoordinates G).injective
    ext z
    apply sub_eq_zero.mp
    apply hs
    intro n
    refine difference_mem_pow p _ _ _ (reduction f ha) (reduction f h) ?_ ?_ n z
    · intro z hz
      rw [hz A s g, Lie.characterValue_zero, Units.val_one, one_mul]
    · intro i z hz
      rw [hz A s g, root_coordinate_zero p hx hu hg i hz, mul_zero]
  dsimp only [a] at he
  rw [AutomorphicAction.conjugation_act] at he
  exact mul_inv_eq_iff_eq_mul.mp he

theorem map_inclusion (f : A →ₐ[k] B) (s : Lie.AffinePoints T A) :
    Lie.affineMap G f (s ≫ iT) = Lie.affineMap T f s ≫ iT := by
  rw [Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]

/-- Specialize the universal conjugate, first at the identity and then at `t`. -/
theorem commute_conj (hx : IsToralTangent ξ x)
    (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    (hg : adjoint G A g (toralVector p ξ) = toralVector p ξ)
    (s t : Lie.AffinePoints T A) : Commute (s ≫ iT) (g * (t ≫ iT) * g⁻¹) := by
  let := p.isSplitTorus.isAffineHom
  let := p.isSplitTorus.smooth
  let := p.isSplitTorus.connectedSpace
  let := CharacterLatticeProof.isDomain_coord T
  let := CoordinateWeights.isNoetherianRing_coord (G := T)
  let D := CharacterUnits.Coord T
  let l : A →ₐ[k] A ⊗[k] D := Algebra.TensorProduct.includeLeft
  let r : D →ₐ[k] A ⊗[k] D := Algebra.TensorProduct.includeRight
  let u := (Lie.pointCoordinates T).symm r
  let ev (t : Lie.AffinePoints T A) := (evaluate t).restrictScalars k
  have hl (t : Lie.AffinePoints T A) : (ev t).comp l = AlgHom.id k A := by
    ext a
    change evaluate t (a ⊗ₜ[k] (1 : D)) = a
    rw [evaluate_tmul, map_one, mul_one]
  have hr (t : Lie.AffinePoints T A) : Lie.affineMap T (ev t) u = t := by
    apply (Lie.pointCoordinates T).injective
    rw [Lie.pointCoordinates_naturality, show Lie.pointCoordinates T u = r from
      (Lie.pointCoordinates T).apply_symm_apply _]
    ext z
    change evaluate t ((1 : A) ⊗ₜ[k] z) = Lie.pointCoordinates T t z
    rw [evaluate_tmul, one_mul]
  let g' := Lie.affineMap G l g
  let y := g' * (u ≫ iT) * g'⁻¹
  have hy (t : Lie.AffinePoints T A) :
      Lie.affineMap G (ev t) y = g * (t ≫ iT) * g⁻¹ := by
    dsimp only [y, g']
    rw [map_mul, map_mul, map_inv, map_inclusion p, hr, ← Lie.affineMap_comp,
      hl, Lie.affineMap_id]
  have h1 : Lie.affineMap G (ev 1) y = 1 := by
    rw [hy, MonObj.one_comp, mul_one, mul_inv_cancel]
  have hs (z : A ⊗[k] D) (hz : ∀ n : ℕ, z ∈ (RingHom.ker (ev 1).toRingHom) ^ n) :
      z = 0 := by
    change ∀ n : ℕ, z ∈ (baseAugmentationIdeal T A) ^ n at hz
    rw [baseAugmentationIdeal_eq] at hz
    exact tensor_separated (augmentationIdeal T) augmentationIdeal_ne_top hz
  have hc := commute_of_reduces p (tangent_map p hx l) (hu.map l)
    (fixed_conj p (fixed_map p hg l) u) (ev 1) h1 hs (Lie.affineMap T l s)
  have h := hc.map (Lie.affineMap G (ev t))
  change Commute (Lie.affineMap G (ev t) (Lie.affineMap T l s ≫ iT))
    (Lie.affineMap G (ev t) y) at h
  rwa [hy, map_inclusion p, ← Lie.affineMap_comp, hl, Lie.affineMap_id] at h

end Langlands.Ngo.ToralStabilizer
