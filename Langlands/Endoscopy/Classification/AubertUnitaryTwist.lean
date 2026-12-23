import Langlands.Endoscopy.Classification.AubertCoefficients
import Langlands.GroupScheme.Rational.AffineWeilPoints

/-! # The unitary GL twist on rational points -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open SimultaneousTransfer Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open GaloisPointComparison BaseChange
open scoped PointInstances
universe u v w i g r o a b d

namespace PrincipalCuts.RestrictedGL

variable (n : ℕ) {F E : Type b} [Field F] [Field E] [Algebra F E] [Module.Finite F E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1)

/-- Restrict the pinned automorphism of the split group over the extension. -/
def restrictPinned (n : ℕ) (F E : Type b) [Field F] [Field E] [Algebra F E] [Module.Finite F E] :
    scheme n F E ≅ scheme n F E where
  hom := AffineWeil.map F E (SplitGL.pinned n E).hom
  inv := AffineWeil.map F E (SplitGL.pinned n E).inv
  hom_inv_id := by rw [← AffineWeil.map_comp, Iso.hom_inv_id, AffineWeil.map_id]
  inv_hom_id := by rw [← AffineWeil.map_comp, Iso.inv_hom_id, AffineWeil.map_id]

/-- Apply the coefficient involution before the pinned inverse transpose. -/
def pinned : scheme n F E ≅ scheme n F E :=
  iso n σ hσ ≪≫ restrictPinned n F E

/-- Algebraic matrix coordinates over the extension field. -/
def rationalMatrix (n : ℕ) (F E : Type b) [Field F] [Field E] [Algebra F E] [Module.Finite F E] :
    rationalPoints (scheme n F E) ≃* Langlands.GeneralLinear n E :=
  (rationalCoeffEquiv F (scheme n F E)).trans (baseMatrix n F E)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 110000 in
private theorem matrix_coeff (x : rationalPoints (scheme n F E)) :
    rationalMatrix n F E (rationalPoints.map (hom n σ) x) = entrywiseAut σ n (rationalMatrix n F E x) := by
  unfold rationalMatrix
  rw [MulEquiv.trans_apply, rationalCoeffEquiv_map, affinePointsTarget_apply,
    baseMatrix_hom n σ, MulEquiv.trans_apply]
  rfl

private theorem split_matrix (x : rationalPoints (SplitGL.scheme n E)) :
    rationalPointsEquiv n (CommRingCat.of E) x =
      affinePointsEquiv (Fin n) (CommRingCat.of E) (CommAlgCat.of (CommRingCat.of E) E)
        (rationalCoeffEquiv E (SplitGL.scheme n E) x) := by
  apply Units.ext
  ext i j
  rw [rationalPointsEquiv_apply_apply, affinePointsEquiv_entry_evaluation]
  change _ = (Scheme.ΓSpecIso (CommRingCat.of E)).hom
    ((rationalCoeffEquiv E (SplitGL.scheme n E) x).left.appTop _)
  rw [rationalCoeffEquiv_left]
  rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 110000 in
private theorem matrix_eq (x : rationalPoints (scheme n F E)) :
    rationalMatrix n F E x = rationalPointsEquiv n (CommRingCat.of E)
      (AffineWeil.rationalPointsEquiv F E (SplitGL.scheme n E) x) := by
  rw [split_matrix, AffineWeil.rationalPointsEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply]
  rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 110000 in
private theorem matrix_restrictPinned (x : rationalPoints (scheme n F E)) :
    rationalMatrix n F E (rationalPoints.map (restrictPinned n F E).hom x) =
      Shimura.KottwitzDual.twist n E (rationalMatrix n F E x) := by
  rw [matrix_eq, matrix_eq]
  exact (congrArg (rationalPointsEquiv n (CommRingCat.of E))
    (AffineWeil.rationalPointsEquiv_map F E (SplitGL.pinned n E).hom x)).trans
      (SplitGL.matrix_pinned n E (AffineWeil.rationalPointsEquiv F E (SplitGL.scheme n E) x))

set_option maxHeartbeats 110000 in
/-- The isomorphism on the restricted group has the prescribed unitary twist on matrices. -/
theorem rationalMatrix_twist (x : rationalPoints (scheme n F E)) :
    rationalMatrix n F E (rationalPoints.mapEquiv (pinned n σ hσ) x) = glTwist σ n hσ (rationalMatrix n F E x) := by
  have he : rationalPoints.mapEquiv (pinned n σ hσ) x =
      rationalPoints.map (restrictPinned n F E).hom (rationalPoints.map (hom n σ) x) := by
    rw [rationalPoints.mapEquiv_apply, rationalPoints.map_apply, rationalPoints.map_apply,
      rationalPoints.map_apply, pinned, Iso.trans_hom, Grp.comp_hom_hom, Category.assoc]
    rfl
  rw [he, matrix_restrictPinned, matrix_coeff]
  rfl

end PrincipalCuts.RestrictedGL
end Langlands.Endoscopy.Classification
