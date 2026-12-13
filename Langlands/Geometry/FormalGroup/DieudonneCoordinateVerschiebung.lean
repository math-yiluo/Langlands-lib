import Langlands.Algebra.PTorsionHopf.PrimitiveGeneration
import Langlands.Geometry.FormalGroup.DieudonneCovectorCotangent
import Langlands.GroupScheme.Cartier.FiniteDualMorphism

/-! # Verschiebung on a finite coordinate bialgebra -/

noncomputable section

open WithConv

namespace Langlands.DieudonneCovectors

open Langlands.Algebra.PTorsionHopf GroupScheme.Cartier.FiniteDual

universe u v

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
variable (A : Type v) [CommRing A] [Bialgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A]

local notation "σ" => frobeniusEquiv k p

/-- On a finite coordinate bialgebra, Verschiebung is the transpose
of Frobenius on the convolution dual, with the inverse scalar twist. -/
def coordinateVerschiebung : A →ₛₗ[(σ).symm.toRingHom] A where
  toFun a := (Module.evalEquiv k A).symm (rootPowFunctional p a)
  map_add' a b := by
    apply (Module.evalEquiv k A).injective
    rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro ξ
    change (σ).symm ((toConv ξ ^ p) (a + b)) =
      (σ).symm ((toConv ξ ^ p) a) + (σ).symm ((toConv ξ ^ p) b)
    rw [show (toConv ξ ^ p) (a + b) = (toConv ξ ^ p) a + (toConv ξ ^ p) b
      from map_add (toConv ξ ^ p).ofConv _ _, map_add]
  map_smul' c a := by
    apply (Module.evalEquiv k A).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro ξ
    change (σ).symm ((toConv ξ ^ p) (c • a)) =
      ((σ).symm c) * (σ).symm ((toConv ξ ^ p) a)
    rw [show (toConv ξ ^ p) (c • a) = c * (toConv ξ ^ p) a
      from map_smul (toConv ξ ^ p).ofConv _ _, map_mul]

@[simp]
theorem coordinateVerschiebung_pairing (a : A) (ξ : Dual k A) :
    ξ (coordinateVerschiebung p k A a) = (σ).symm ((ξ ^ p) a) :=
  LinearMap.congr_fun ((Module.evalEquiv k A).apply_symm_apply (rootPowFunctional p a)) ξ.ofConv

theorem coordinateVerschiebung_counit (a : A) :
    Bialgebra.counitAlgHom k A (coordinateVerschiebung p k A a) =
      (σ).symm (Bialgebra.counitAlgHom k A a) := by
  have h := coordinateVerschiebung_pairing p k A a (1 : Dual k A)
  rw [one_pow, one_apply', one_apply'] at h
  exact h

theorem coordinateVerschiebung_mem_augmentation {a : A} (ha : a ∈ augmentation k A) :
    coordinateVerschiebung p k A a ∈ augmentation k A := by
  change Bialgebra.counitAlgHom k A (coordinateVerschiebung p k A a) = 0
  change Bialgebra.counitAlgHom k A a = 0 at ha
  rw [coordinateVerschiebung_counit, ha, map_zero]

/-- Vanishing of Frobenius on the dual augmentation ideal forces
coordinate Verschiebung to vanish on the original augmentation ideal. -/
theorem coordinateVerschiebung_eq_zero_of_dual_augmentation
    (h : ∀ ξ ∈ (augIdeal (k := k) (A := A)), ξ ^ p = 0)
    {a : A} (ha : a ∈ augmentation k A) : coordinateVerschiebung p k A a = 0 := by
  have hε : Coalgebra.counit (R := k) a = 0 := ha
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro ξ
  change toConv ξ (coordinateVerschiebung p k A a) = 0
  rw [coordinateVerschiebung_pairing]
  have hdecomp : toConv ξ = (toConv ξ - ξ 1 • 1) + ξ 1 • 1 := (sub_add_cancel _ _).symm
  nth_rw 1 [hdecomp]
  rw [convPow_char_add, h _ (sub_smul_one_mem_augIdeal (toConv ξ)), convPow_char_smul,
    one_pow, one_apply', hε, mul_zero]
  simp

/-- Coordinate Verschiebung is natural for homomorphisms of the finite
bialgebras. -/
theorem coordinateVerschiebung_natural {B : Type v} [CommRing B] [Bialgebra k B]
    [Coalgebra.IsCocomm k B] [Module.Finite k B] (f : A →ₐc[k] B) (a : A) :
    f (coordinateVerschiebung p k A a) = coordinateVerschiebung p k B (f a) := by
  apply (Module.evalEquiv k B).injective
  apply LinearMap.ext
  intro ξ
  change toConv ξ (f (coordinateVerschiebung p k A a)) =
    toConv ξ (coordinateVerschiebung p k B (f a))
  rw [← dualBialgHom_apply f, coordinateVerschiebung_pairing, coordinateVerschiebung_pairing,
    ← map_pow, dualBialgHom_apply]

end Langlands.DieudonneCovectors
