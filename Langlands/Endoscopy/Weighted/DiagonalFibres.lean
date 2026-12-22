import Langlands.Endoscopy.Weighted.DiagonalGalois
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Freeness and prescribed Frobenius on the descended charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Langlands.Galois.FiniteField
open scoped TensorProduct

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) (side : Bool)

theorem splitEquiv_symm_fixed (x : P.rationalPatch side) :
    (P.splitEquiv side).symm x.val = 1 ⊗ₜ[k] x :=
  (P.splitEquiv side).symm_apply_eq.mpr ((P.descent side).descentEquiv_one_tmul x).symm

variable [NeZero n]

/-- Equality of two translates at any ring point forces the deck elements to coincide. -/
theorem rationalDeck_free {R : Type*} [CommRing R] [Nontrivial R]
    (f : P.rationalPatch side →+* R) {ξ η : rootsOfUnity n K}
    (h : ∀ x, f (P.rationalDeck side ξ x) = f (P.rationalDeck side η x)) : ξ = η := by
  let _ := (f.comp (algebraMap k _)).toAlgebra
  let g : P.rationalPatch side →ₐ[k] R := { f with commutes' := fun _ => rfl }
  let F : P.Patch side →ₐ[K] K ⊗[k] R :=
    (Algebra.TensorProduct.map (AlgHom.id K K) g).comp (P.splitEquiv side).symm.toAlgHom
  have hf (x : P.rationalPatch side) : F x.val = 1 ⊗ₜ[k] f x := by
    simp only [F, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, splitEquiv_symm_fixed]
    rfl
  apply P.deck_free side F.toRingHom
  intro y
  change F (P.deck side ξ y) = F (P.deck side η y)
  induction y using (P.descent side).induction_on with
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  | tmul a x =>
    simp only [map_mul, AlgEquiv.commutes]
    congr 1
    change F (P.rationalDeck side ξ x).val = F (P.rationalDeck side η x).val
    rw [hf, hf, h]

/-- On the `true` chart Frobenius gives the primitive generator, on `false` the identity. -/
def multiplier : rootsOfUnity n K := if side then P.primitive.toRootsOfUnity else 1

theorem frobenius_origin (x : P.Patch side) :
    arithmetic k K (P.origin side x) =
      P.origin side (P.deck side (P.multiplier side) (P.transport side (arithmetic k K) x)) := by
  have he : (arithmetic k K).toRingEquiv.toRingHom.comp (P.origin side).toRingHom =
      (P.origin side).toRingHom.comp
        ((P.scale side (P.multiplier side)).toRingHom.comp (P.transport side (arithmetic k K))) := by
    apply (P.chart side).ringHom_ext n
    · intro a
      simp
    · simp
    · intro σ
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        origin_z, transport_z, scale_z, map_mul, AlgHom.commutes]
      cases side
      · simp [multiplier]
      · exact P.frobenius σ
  exact DFunLike.congr_fun he x

/-- The prescribed point of the descended chart, with coordinates in `K`. -/
def marked : P.rationalPatch side →ₐ[k] K :=
  ((P.origin side).restrictScalars k).comp (P.rationalPatch side).val

theorem frobenius_marked (x : P.rationalPatch side) :
    arithmetic k K (P.marked side x) =
      P.marked side (P.rationalDeck side (P.multiplier side) x) := by
  have hx : P.transport side (arithmetic k K) x.val = x.val := x.property _
  change arithmetic k K (P.origin side x.val) = P.origin side (P.deck side _ x.val)
  rw [frobenius_origin, hx]

end Langlands.Endoscopy.Weighted.DiagonalPencil
