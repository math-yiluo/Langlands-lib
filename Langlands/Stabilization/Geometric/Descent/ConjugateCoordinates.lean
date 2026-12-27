import Langlands.GroupScheme.GaloisPointDescent
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Regular coordinates for pairs of rational points conjugated over an extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.ConjugateCoordinates

open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme GaloisPoint

variable {F L : Type u} [Field F] [Field L] [Algebra F L]

section Tensor

variable {R : Type u} [CommRing R] [Algebra F R]

/-- Specialize the regular functions at a rational point, keeping the coefficients in `L`. -/
def specialize (ψ : R →ₐ[F] F) : R ⊗[F] L →ₐ[F] L :=
  Algebra.TensorProduct.lift ((Algebra.ofId F L).comp ψ) (AlgHom.id F L)
    fun _ _ => Commute.all _ _

theorem specialize_tmul (ψ : R →ₐ[F] F) (r : R) (x : L) :
    specialize ψ (r ⊗ₜ[F] x) = algebraMap F L (ψ r) * x := by
  rw [specialize, Algebra.TensorProduct.lift_tmul]
  rfl

theorem specialize_left (ψ : R →ₐ[F] F) :
    (specialize (L := L) ψ).comp (Algebra.TensorProduct.includeLeft : R →ₐ[F] R ⊗[F] L) =
      (Algebra.ofId F L).comp ψ := by
  ext r
  change specialize ψ (r ⊗ₜ[F] (1 : L)) = _
  rw [specialize_tmul, mul_one]
  rfl

theorem specialize_right (ψ : R →ₐ[F] F) :
    (specialize (L := L) ψ).comp (Algebra.TensorProduct.includeRight : L →ₐ[F] R ⊗[F] L) =
      AlgHom.id F L := by
  ext x
  change specialize ψ ((1 : R) ⊗ₜ[F] x) = x
  rw [specialize_tmul, map_one, map_one, one_mul]

/-- Extract an `F`-coordinate uniformly at all rational specializations. -/
theorem contract (p : L →ₗ[F] F) (a : R ⊗[F] L) :
    ∃ b : R, ∀ ψ : R →ₐ[F] F, p (specialize ψ a) = ψ b := by
  refine TensorProduct.inductionOn a ?_ ?_
  · intro r x
    refine ⟨r * algebraMap F R (p x), fun ψ => ?_⟩
    rw [specialize_tmul, ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul, ψ.commutes]
    rfl
  · intro u₁ u₂ ha hb
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, fun ψ => by rw [map_add, map_add, hu, hv, map_add]⟩

end Tensor

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

private theorem coordinates_map {A B : Type u} [CommRing A] [Algebra F A]
    [CommRing B] [Algebra F B] (f : A →ₐ[F] B) (x : Lie.AffinePoints G A) :
    coordinates F G B (Lie.affineMap G f x) = f.comp (coordinates F G A x) := by
  ext r
  rw [coordinates_apply, AlgHom.comp_apply, coordinates_apply]
  exact G.affinePointEvaluation_map (CommAlgCat.ofHom f) x r

/-- The conjugate of the generic point over the scalar extension. -/
def conjugated (g : Lie.AffinePoints G L) :
    Lie.AffinePoints G (AffineCoordinateRing F G.X ⊗[F] L) :=
  let R := AffineCoordinateRing F G.X
  let h := Lie.affineMap G (Algebra.TensorProduct.includeRight : L →ₐ[F] R ⊗[F] L) g
  let u := (coordinates F G R).symm (AlgHom.id F R)
  h * Lie.affineMap G (Algebra.TensorProduct.includeLeft : R →ₐ[F] R ⊗[F] L) u * h⁻¹

theorem conjugated_apply (g : Lie.AffinePoints G L) (x : Lie.AffinePoints G F) :
    Lie.affineMap G (specialize (coordinates F G F x)) (conjugated g) =
      g * extend F L G x * g⁻¹ := by
  unfold conjugated
  dsimp only
  rw [map_mul, map_mul, map_inv, ← Lie.affineMap_comp, specialize_right, Lie.affineMap_id,
    ← Lie.affineMap_comp, specialize_left, Lie.affineMap_comp]
  have he : Lie.affineMap G (coordinates F G F x)
      ((coordinates F G (AffineCoordinateRing F G.X)).symm (AlgHom.id F _)) = x := by
    apply (coordinates F G F).injective
    rw [coordinates_map, Equiv.apply_symm_apply]
    rfl
  rw [he]
  rfl

/-- Each output coordinate agrees with one regular function over the base field
on every rational pair related by this fixed geometric conjugation. -/
theorem exists_regular (g : Lie.AffinePoints G L) (a : AffineCoordinateRing F G.X) :
    ∃ b : AffineCoordinateRing F G.X, ∀ x y : Lie.AffinePoints G F,
      g * extend F L G x * g⁻¹ = extend F L G y →
      coordinates F G F y a = coordinates F G F x b := by
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F L)
    (LinearMap.ker_eq_bot.mpr (algebraMap F L).injective)
  obtain ⟨b, hb⟩ := contract p (coordinates F G _ (conjugated g) a)
  refine ⟨b, fun x y h => ?_⟩
  have he := conjugated_apply g x |>.trans h
  have hc := congrArg (fun t => coordinates F G L t a) he
  dsimp only at hc
  rw [coordinates_map, AlgHom.comp_apply, coordinates_extend] at hc
  rw [← hb, hc]
  exact (LinearMap.congr_fun hp (coordinates F G F y a)).symm

end Langlands.Stabilization.Geometric.Descent.ConjugateCoordinates
