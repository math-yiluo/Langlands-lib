import Langlands.Ngo.CameralWallRegular
import Langlands.GroupScheme.Reductive.LocalWeylNormalizationField

/-! # Conjugation formulas over a root hyperplane -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Cameral.Wall
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

local notation "R" => CommRingCat.of k
private local instance : IsAffineHom (Ga k).X.hom := VectorGroup.isAffineHom_groupScheme R 1

/-- The root parametrization evaluated at an affine scalar. -/
def point (xp : Ga k ⟶ G) (c : A) : Lie.AffinePoints G A :=
  rootPoint xp ((algSpec R).obj (op (.of R A))) ((Scheme.ΓSpecIso (.of A)).inv c)

theorem map_point (xp : Ga k ⟶ G) (f : A →ₐ[k] B) (c : A) :
    Lie.affineMap G f (point xp c) = point xp (f c) := by
  rw [Lie.affineMap_apply, point, comp_rootPoint, algSpec_map_appTop]
  rfl

private theorem point_add (xp : Ga k ⟶ G) (c d : A) :
    point xp (c + d) = point xp c * point xp d := by
  rw [point, map_add, rootPoint_add]
  rfl

variable [IsAffineHom G.X.hom] (p : SplitPinning G)
  {α : characterLattice p.torus} {xp : Ga k ⟶ G}

/-- Conjugation of a torus point by a root point over an arbitrary algebra. -/
theorem conj_torus (hp : VectorGroup.IsTorusEquivariant p.inclusion xp α)
    (t : Lie.AffinePoints p.torus.toGrp A) (c : A) :
    point xp c * (t ≫ p.inclusion.hom.hom) * (point xp c)⁻¹ =
      point xp (c - (Lie.characterValue α t : A) * c) * (t ≫ p.inclusion.hom.hom) := by
  have h : (t ≫ p.inclusion.hom.hom) * point xp c * (t ≫ p.inclusion.hom.hom)⁻¹ =
      point xp ((Lie.characterValue α t : A) * c) := by
    rw [point, rootPoint, hp, VectorGroup.charValue_affine α (CommAlgCat.of R A) t,
      point, map_mul]
    rfl
  rw [mul_inv_eq_iff_eq_mul] at h
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, h, ← mul_assoc, ← point_add, sub_add_cancel]

private lemma dual_diff (u : DualNumber A) (hu : u.fst = 1) (c : A) :
    (TrivSqZeroExt.inl c : DualNumber A) - u * TrivSqZeroExt.inl c =
      TrivSqZeroExt.inr (-(u.snd * c)) := by
  apply TrivSqZeroExt.ext <;> simp [hu, TrivSqZeroExt.snd_mul, mul_comm]

/-- The adjoint action on a toral tangent is translation along the root line. -/
theorem adjoint_point (hp : VectorGroup.IsTorusEquivariant p.inclusion xp α)
    {ξ : lieKernel p.torus.toGrp A}
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A} (hx : IsToralTangent ξ x) (c : A) :
    adjoint G A (point xp c) (toralVector p ξ) = toralVector p ξ +
      (-(x (toralLinear k α) * c)) • Kostant.extend A (Lie.targetMapLinear xp k (gaEpsilon k)) := by
  have hY := lieKernelMapLinear_val_of_val xp (Algebra.ofId R A) _
    (targetMap_gaEpsilon_val xp R)
  rw [add_comm, hx]
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [adjoint_val, Lie.constant, map_point]
  change _ = ((-((Lie.characterValue α ξ.val : DualNumber A).snd * c)) •
    Kostant.extend A (Lie.targetMapLinear xp k (gaEpsilon k))).toMul.val *
      (ξ.val ≫ p.inclusion.hom.hom)
  change (Kostant.extend A (Lie.targetMapLinear xp k (gaEpsilon k))).toMul.val = _ at hY
  rw [smul_val_of_val xp _ hY]
  have hu : (Lie.characterValue α ξ.val : DualNumber A).fst = 1 :=
    tangent_fst α (Additive.ofMul ξ)
  change point xp (TrivSqZeroExt.inl c : DualNumber A) * (ξ.val ≫ p.inclusion.hom.hom) *
    (point xp (TrivSqZeroExt.inl c : DualNumber A))⁻¹ = _
  rw [conj_torus p hp, dual_diff _ hu]
  rfl

theorem adjoint_point_of_mul (hp : VectorGroup.IsTorusEquivariant p.inclusion xp α)
    {ξ : lieKernel p.torus.toGrp A}
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A} (hx : IsToralTangent ξ x)
    {c : A} (hc : x (toralLinear k α) * c = -1) :
    adjoint G A (point xp c) (toralVector p ξ) = toralVector p ξ +
      Kostant.extend A (Lie.targetMapLinear xp k (gaEpsilon k)) := by
  rw [adjoint_point p hp hx, hc, neg_neg, one_smul]

end Langlands.Ngo.Cameral.Wall
