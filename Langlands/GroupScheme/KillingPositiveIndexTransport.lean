import Langlands.GroupScheme.KottwitzSignProductFormulaStatement
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality
import Langlands.GroupScheme.Lie.BracketBaseChange
import Mathlib.Algebra.Lie.Killing

/-! # The positive Killing index under isomorphism and extension of scalars -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme

/-- The positive index of inertia is unchanged by a linear isomorphism carrying one bilinear form
to the other. -/
theorem positiveInertiaIndex_congr {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (φ : K →+* ℝ) {B : LinearMap.BilinForm K V}
    {B' : LinearMap.BilinForm K V'} (e : V ≃ₗ[K] V') (h : ∀ x y, B' (e x) (e y) = B x y) :
    positiveInertiaIndex φ B' = positiveInertiaIndex φ B := by
  unfold positiveInertiaIndex
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨W, rfl, hW⟩
    refine ⟨W.map (e.symm : V' →ₗ[K] V), LinearEquiv.finrank_map_eq e.symm W, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ hne
    have hu0 : u ≠ 0 := fun h0 => hne (by simp [h0])
    have hpos := hW u hu hu0
    rw [← e.apply_symm_apply u, h] at hpos
    simpa using hpos
  · rintro ⟨W, rfl, hW⟩
    refine ⟨W.map (e : V →ₗ[K] V'), LinearEquiv.finrank_map_eq e W, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ hne
    have hu0 : u ≠ 0 := fun h0 => hne (by simp [h0])
    simpa [h] using hW u hu hu0

section Iso

variable {k : Type u} [Field k] {G G' : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom]

/-- The equivalence of tangent Lie algebras induced by an isomorphism of affine groups. -/
def lieKernelLieEquivOfIso (e : G ≅ G') (K : Type u) [CommRing K] [Algebra k K] :
    Additive (lieKernel G K) ≃ₗ⁅K⁆ Additive (lieKernel G' K) :=
  { Lie.targetMapLieHom (R := CommRingCat.of k) e.hom K with
    invFun := Lie.targetMapLieHom (R := CommRingCat.of k) e.inv K
    left_inv := fun x => by
      change (Lie.targetMapLieHom e.inv K).comp (Lie.targetMapLieHom e.hom K) x = x
      rw [← Lie.targetMapLieHom_comp, e.hom_inv_id, Lie.targetMapLieHom_id]
      rfl
    right_inv := fun x => by
      change (Lie.targetMapLieHom e.hom K).comp (Lie.targetMapLieHom e.inv K) x = x
      rw [← Lie.targetMapLieHom_comp, e.inv_hom_id, Lie.targetMapLieHom_id]
      rfl }

/-- Isomorphic affine groups have the same positive Killing index. -/
theorem killingPositiveIndex_eq_of_iso (e : G ≅ G') (K : Type u) [Field K] [Algebra k K]
    (φ : K →+* ℝ) : killingPositiveIndex G K φ = killingPositiveIndex G' K φ := by
  let E := lieKernelLieEquivOfIso e K
  have h : ∀ x y, killingForm K (Additive (lieKernel G' K)) (E x) (E y) =
      killingForm K (Additive (lieKernel G K)) x y :=
    fun x y => LieAlgebra.killingForm_of_equiv_apply E x y
  exact (positiveInertiaIndex_congr φ E.toLinearEquiv h).symm

end Iso

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The positive Killing index of `G` read through a field `K` over `k` equals that of the base
change `G_K` over `K`. -/
theorem killingPositiveIndex_baseChangeField {k : Type u} [Field k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (K : Type u) [Field K] [Algebra k K]
    [IsAffineHom (baseChangeField G K).X.hom] (φ : K →+* ℝ) :
    killingPositiveIndex (baseChangeField G K) K φ = killingPositiveIndex G K φ := by
  let E := Lie.kernelBaseChangeLieEquiv k K G
  have h : ∀ x y, killingForm K (Additive (lieKernel G K)) (E x) (E y) =
      killingForm K (Additive (lieKernel (baseChangeField G K) K)) x y :=
    fun x y => LieAlgebra.killingForm_of_equiv_apply E x y
  exact (positiveInertiaIndex_congr φ E.toLinearEquiv h).symm

end Langlands.GroupScheme
