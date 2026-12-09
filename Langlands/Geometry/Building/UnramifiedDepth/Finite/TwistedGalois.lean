import Langlands.Geometry.Building.UnramifiedDepth.Finite.TwistedTower
import Langlands.Geometry.Building.UnramifiedDepth.Finite.LieGalois
import Langlands.GroupScheme.IntegralModel.DescendedCokernelEvaluation
import Langlands.Geometry.Building.RootBuildingGaloisFieldExtension

/-! # Galois equivariance of the translated coefficient comparison -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Geometry.Building

section BaseChange

variable {k K R : Type u} [Field k] [Field K] [Algebra k K] [CommRing R] [Algebra R K]
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- The differential of a base-changed map intertwines coefficient conjugation. -/
theorem map_baseChange_coefficientAction (f : G ⟶ H) (σ : K ≃ₐ[k] K)
    (X : GenericLie R (baseChanged k K G)) :
    GenericLie.map R ((GroupScheme.baseChange (baseMap k K)).map f)
        (genericLieCoefficientAction G σ X) =
      genericLieCoefficientAction H σ
        (GenericLie.map R ((GroupScheme.baseChange (baseMap k K)).map f) X) := by
  simp only [GenericLie.map_apply, genericLieCoefficientAction_apply, LinearEquiv.apply_symm_apply]
  exact congrArg (GenericLie.equiv R (baseChanged k K H)).symm
    (Lie.baseChangeGaloisEquiv_target k K f σ (GenericLie.equiv R (baseChanged k K G) X))

end BaseChange

section TwistedLie

variable (l L K : Type u) [Field l] [Field L] [Field K]
  [Algebra l L] [Algebra L K] [Algebra l K] [IsScalarTower l L K]
  {G : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
  (f : baseChanged l K G ⟶ H)
  (R A : Type u) [CommRing R] [CommRing A] [Algebra R L] [Algebra A K]

omit [CommRing R] [Algebra R L] in
/-- Translating by a rational point over the finite field preserves semilinear
equivariance of the upper Lie map. -/
theorem upperLieMap_twisted_coefficientAction
    (q : rationalPoints G) (σ : L ≃ₐ[l] L) (τ : K ≃ₐ[l] K)
    (a : GenericLie A H →+ GenericLie A H)
    (h : ∀ x : L, algebraMap L K (σ x) = τ (algebraMap L K x))
    (ha : Function.Semiconj (GenericLie.map A f) (genericLieCoefficientAction G τ) a) :
    Function.Semiconj (translatedUpperLieMap l L K f R A q) (genericLieCoefficientAction G σ) a := by
  intro X
  let p := rationalPoints.map f (rationalExtend l K G q)
  change upperLieMap l L K (f ≫ (H.innerIso p).hom) R A (genericLieCoefficientAction G σ X) =
    a (upperLieMap l L K (f ≫ (H.innerIso p).hom) R A X)
  let j := (GroupScheme.baseChange (baseMap l K)).map (G.innerIso q).hom
  have hj : j ≫ f = f ≫ (H.innerIso p).hom := by
    dsimp only [j]
    rw [baseChange_innerIso_hom, ← rationalExtend_eq_baseChangeBasePoint,
      GroupScheme.innerIso_hom_comp]
    rfl
  apply upperLieMap_coefficientAction l L K _ R A σ τ a h _ X
  intro Y
  rw [← hj, GenericLie.map_comp, map_baseChange_coefficientAction, ha _,
    ← GenericLie.map_comp]

end TwistedLie

section TwistedPoints

variable (k l L K : Type u) [Field k] [Field l] [Field L] [Field K]
  [Algebra k l] [Algebra l L] [Algebra l K] [Algebra k K] [IsScalarTower k l K]
  [Algebra L K] [IsScalarTower l L K]
  (G : GroupScheme (Spec (CommRingCat.of k)))

local notation "Gₗ" => baseChanged k l G
local notation "G_L" => baseChanged l L (baseChanged k l G)

/-- The upper point map followed by the rational translation intertwines
coefficient actions over the finite field. -/
theorem twistedUpperPointMap_conjugate
    (q : rationalPoints Gₗ) (σ : L ≃ₐ[l] L) (τ : K ≃ₐ[l] K)
    (h : ∀ x : L, algebraMap L K (σ x) = τ (algebraMap L K x)) :
    Function.Semiconj (translatedUpperPointMap k l L K G q) (rationalConjugate l L Gₗ σ)
      (rationalConjugate k K G (τ.restrictScalars k)) := by
  intro z
  let p := upperGroupPointMap k l L K G (rationalExtend l L Gₗ q)
  change (MulAut.conj p) (upperGroupPointMap k l L K G (rationalConjugate l L Gₗ σ z)) =
    rationalConjugate k K G (τ.restrictScalars k) ((MulAut.conj p) (upperGroupPointMap k l L K G z))
  have hp : rationalConjugate k K G (τ.restrictScalars k) p = p := by
    rw [← upperGroupPointMap_conjugate k l L K G σ τ h (rationalExtend l L Gₗ q),
      rationalConjugate_rationalExtend]
  rw [upperGroupPointMap_conjugate k l L K G σ τ h]
  simp only [MulAut.conj_apply, map_mul, map_inv, hp]

end TwistedPoints

end Langlands.Geometry.Building
