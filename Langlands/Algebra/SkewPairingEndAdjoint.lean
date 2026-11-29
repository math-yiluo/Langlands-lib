import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Projection

/-! # Adjoint involution of a perfect skew pairing -/

namespace Langlands.Algebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (B : M ≃ₗ[R] Module.Dual R M) (hB : ∀ x y, B x y = -B y x)

/-- The adjoint is obtained by transporting precomposition on the dual along
 the equivalence of a perfect pairing. -/
def skewPairingAdjoint (f : Module.End R M) : Module.End R M :=
  B.symm.toLinearMap.comp (f.dualMap.comp B.toLinearMap)

lemma skewPairingAdjoint_left (f : Module.End R M) (x y : M) :
    B (skewPairingAdjoint B f x) y = B x (f y) := by
  have h := B.apply_symm_apply (f.dualMap (B x))
  exact DFunLike.congr_fun h y

include hB in
lemma skewPairingAdjoint_right (f : Module.End R M) (x y : M) :
    B x (skewPairingAdjoint B f y) = B (f x) y := by
  rw [hB x, skewPairingAdjoint_left, ← hB]

/-- A perfect skew pairing makes the endomorphism ring a star ring. -/
@[instance_reducible]
def skewPairingStarRing : StarRing (Module.End R M) where
  star := skewPairingAdjoint B
  star_involutive f := by
    ext x
    apply B.injective
    ext y
    rw [skewPairingAdjoint_left, skewPairingAdjoint_right B hB]
  star_mul f g := by
    ext x
    apply B.injective
    ext y
    change B (skewPairingAdjoint B (f * g) x) y = B (skewPairingAdjoint B g (skewPairingAdjoint B f x)) y
    rw [skewPairingAdjoint_left, skewPairingAdjoint_left, skewPairingAdjoint_left]
    rfl
  star_add f g := by
    ext x
    apply B.injective
    ext y
    change B (skewPairingAdjoint B (f + g) x) y =
      B (skewPairingAdjoint B f x + skewPairingAdjoint B g x) y
    simp only [skewPairingAdjoint_left, LinearMap.add_apply, map_add]

include hB in
/-- Pairing against all elements in the first argument determines the second argument. -/
lemma eq_of_skewPairing_right {x y : M} (h : ∀ z, B z x = B z y) : x = y := by
  apply B.injective
  ext z
  rw [hB x z, hB y z, h z]

variable {L N : Submodule R M} (hLN : IsCompl L N)
  (hL : ∀ y, y ∈ L ↔ ∀ x ∈ L, B x y = 0)

include hB hL in
/-- The adjoint of a projection onto a self-annihilating summand kills its image. -/
lemma skewPairingAdjoint_projection_mul :
    skewPairingAdjoint B (L.projection N hLN) * L.projection N hLN = 0 := by
  ext y
  apply eq_of_skewPairing_right B hB
  intro x
  change B x (skewPairingAdjoint B (L.projection N hLN) (L.projection N hLN y)) = B x 0
  rw [skewPairingAdjoint_right B hB, map_zero]
  exact (hL _).mp (L.projection_apply_mem hLN y) _ (L.projection_apply_mem hLN x)

include hB hL in
/-- The complement of the adjoint of this projection takes values in its image. -/
lemma projection_mul_one_sub_skewPairingAdjoint :
    L.projection N hLN * (1 - skewPairingAdjoint B (L.projection N hLN)) =
      1 - skewPairingAdjoint B (L.projection N hLN) := by
  ext y
  change L.projection N hLN (y - skewPairingAdjoint B (L.projection N hLN) y) =
    y - skewPairingAdjoint B (L.projection N hLN) y
  apply L.projection_apply_of_mem_left hLN
  apply (hL _).mpr
  intro x hx
  rw [map_sub, skewPairingAdjoint_right B hB, L.projection_apply_of_mem_left hLN hx, sub_self]

end Langlands.Algebra
