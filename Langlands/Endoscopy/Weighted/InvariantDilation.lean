import Langlands.Endoscopy.Weighted.DiagonalMonodromy
import Langlands.AlgebraicGeometry.LinearSystem.Morphism

/-! # Dilation of invariant points and elliptic monodromy -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo InvariantCoordinates MvPolynomial

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {R : RootDatum ι U V}
    [Module.Free ℤ U] [Module.Finite ℤ U] {D : BasedDatum} {S : Set D.I}
    {k L : Type*} [Field k] [Field L] [Algebra k L] (T : ToralGenerators k R)

namespace InvariantCoordinates

/-- Dilation in homogeneous generator coordinates. -/
def dilatePoint (c : L) (b : toralInvariants k R →ₐ[k] L) : toralInvariants k R →ₐ[k] L :=
  point T fun i => c ^ T.degree i * b (T.equiv (X i))

theorem dilatePoint_generator (c : L) (b : toralInvariants k R →ₐ[k] L) (i) :
    dilatePoint T c b (T.equiv (X i)) = c ^ T.degree i * b (T.equiv (X i)) :=
  point_generator T _ i

theorem dilatePoint_inv {c : L} (hc : c ≠ 0) (b : toralInvariants k R →ₐ[k] L) :
    dilatePoint T c⁻¹ (dilatePoint T c b) = b := by
  apply point_ext T
  intro i
  rw [dilatePoint_generator, dilatePoint_generator, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hc, one_pow, one_mul]

end InvariantCoordinates

namespace LeviQuotientChart
variable (C : LeviQuotientChart D S R)
local notation "I" => Fin (Module.finrank ℤ U)

private theorem lift_coordinates (B : Module.Basis I ℤ U) (Y : ToralPoint D L)
    (p : toralAlgebra k U) :
    C.lift k Y p = aeval (fun i => Y (C.weight.symm (B i))) (toralCoordinates k B p) := by
  have he : (C.lift k Y).comp (toralCoordinates k B).symm.toAlgHom =
      aeval (fun i => Y (C.weight.symm (B i))) := by
    ext i
    rw [AlgHom.comp_apply, aeval_X]
    change C.lift k Y ((toralCoordinates k B).symm (X i)) = _
    rw [← toralCoordinates_linear k B i, AlgEquiv.symm_apply_apply]
    simpa only [LinearEquiv.apply_symm_apply] using C.lift_linear k Y (C.weight.symm (B i))
  rw [← he, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply]

theorem point_smul (c : L) (Y : ToralPoint D L) :
    C.point k (c • Y) = dilatePoint T c (C.point k Y) := by
  apply point_ext T
  intro i
  rw [dilatePoint_generator]
  let B := Module.finBasis ℤ U
  change C.lift k (c • Y) (T.equiv (X i)).val = c ^ T.degree i * C.lift k Y (T.equiv (X i)).val
  rw [C.lift_coordinates B, C.lift_coordinates B]
  exact Langlands.AlgebraicGeometry.LinearSystem.eval₂_mul_of_isHomogeneous (algebraMap k L)
    (fun j => Y (C.weight.symm (B j))) c (T.homogeneous B i)

variable {C} {F : Type*} [Field F] [Algebra F L]

theorem EllipticMonodromy.dilate {b : toralInvariants k R →ₐ[k] L}
    (hb : C.EllipticMonodromy F L b) {c : L} (hc : c ≠ 0)
    (hfix : ∀ σ : Gal(L/F), σ c = c) :
    C.EllipticMonodromy F L (dilatePoint T c b) := by
  obtain ⟨⟨Y, rfl⟩, σ, hσ⟩ := hb
  refine ⟨⟨c • Y, C.point_smul T c Y⟩, σ, ?_⟩
  intro Z hZ
  have he : C.point k (c⁻¹ • Z) = C.point k Y := by
    rw [C.point_smul T, hZ, dilatePoint_inv T hc]
  obtain ⟨hr, w, hw, hell, ht⟩ := hσ _ he
  refine ⟨fun i h => hr i ?_, w, hw, hell, fun χ => ?_⟩
  · change c⁻¹ * Z (D.datum.root i) = 0
    rw [h, mul_zero]
  · have hh := ht χ
    change σ (c⁻¹ * Z χ) = c⁻¹ * weylPoint w Z χ at hh
    rw [map_mul, map_inv₀, hfix σ] at hh
    exact mul_left_cancel₀ (inv_ne_zero hc) hh

end LeviQuotientChart
end Langlands.Endoscopy.Weighted
