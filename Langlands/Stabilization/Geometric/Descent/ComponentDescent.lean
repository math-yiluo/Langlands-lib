import Langlands.Stabilization.Geometric.Descent.Components
import Langlands.GroupScheme.AlgebraicGaloisPointDescent

/-! # Descent of geometric components to points of the quotient -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.IdentityComponent GroupScheme.GaloisPointComparison

variable {F : Type u} [Field F] (L : Type u) [Field L] [Algebra F L]
  {H : GroupScheme (Spec (CommRingCat.of F))} [Smooth H.X.hom] [IsAffineHom H.X.hom]

namespace Components.Model

variable (m : Model H)

/-- The geometric component comparison written in coefficient coordinates. -/
def onGeometric : RationalComponentQuotient (baseChanged F L H) →*
    m.group.affinePoints (CommAlgCat.of F L) :=
  (baseChangeCoeffEquiv F L m.group).toMonoidHom.comp (m.extend L).comparison

theorem onGeometric_projection (y : rationalPoints (baseChanged F L H)) :
    m.onGeometric L (rationalComponentProjection _ y) =
      H.affinePointsTarget m.proj (CommAlgCat.of F L) (baseChangeCoeffEquiv F L H y) :=
  baseChangeCoeffEquiv_map F L m.proj y

theorem onGeometric_conjugate (σ : L ≃ₐ[F] L) (q : RationalComponentQuotient (baseChanged F L H)) :
    m.onGeometric L (rationalComponentConjugate F L H σ q) =
      GaloisPoint.conjugate F L m.group σ (m.onGeometric L q) := by
  obtain ⟨y, rfl⟩ := rationalComponentProjection_surjective _ q
  rw [rationalComponentConjugate_projection, onGeometric_projection, onGeometric_projection,
    baseChangeCoeffEquiv_rationalConjugate]
  exact (H.affinePointAut_target m.proj σ _).symm

theorem onGeometric_injective : Function.Injective (m.onGeometric L) :=
  (baseChangeCoeffEquiv F L m.group).injective.comp (m.extend L).comparison_injective

/-- Over an algebraically closed field the comparison is bijective.
 Equivariance then identifies its fixed groups. -/
def onFixed [IsAlgClosed L] : rationalComponentFixedSubgroup F L H ≃*
    GaloisPoint.fixedSubgroup F L m.group := by
  let f := (m.onGeometric L).comp (rationalComponentFixedSubgroup F L H).subtype
  have hf : ∀ q, f q ∈ GaloisPoint.fixedSubgroup F L m.group := by
    intro q σ
    change GaloisPoint.conjugate F L m.group σ (m.onGeometric L q.val) = m.onGeometric L q.val
    rw [← onGeometric_conjugate, q.property σ]
  apply MulEquiv.ofBijective (f.codRestrict _ hf)
  constructor
  · intro q r he
    exact Subtype.ext (m.onGeometric_injective L (congrArg Subtype.val he))
  · intro y
    have hs : Function.Surjective (m.onGeometric L) :=
      (baseChangeCoeffEquiv F L m.group).surjective.comp (m.extend L).comparison_surjective
    obtain ⟨q, hq⟩ := hs y.val
    refine ⟨⟨q, fun σ => m.onGeometric_injective L ?_⟩, Subtype.ext hq⟩
    rw [onGeometric_conjugate, hq, y.property σ]

variable [IsAlgClosed L] [IsGalois F L]

/-- Rational points of the component scheme as invariant geometric
 components. The extension may have infinite degree. -/
def fixedEquiv : rationalPoints m.group ≃* rationalComponentFixedSubgroup F L H := by
  let := m.affine
  have : IsAffine m.group.X.left := isAffine_of_isAffineHom m.group.X.hom
  exact ((rationalCoeffEquiv F m.group).trans (GaloisPoint.algebraicFixedEquiv F L m.group)).trans
    (m.onFixed L).symm

theorem fixedEquiv_spec (z : rationalPoints m.group) :
    m.onGeometric L (m.fixedEquiv L z).val =
      GaloisPoint.extend F L m.group (rationalCoeffEquiv F m.group z) := by
  let := m.affine
  have : IsAffine m.group.X.left := isAffine_of_isAffineHom m.group.X.hom
  exact congrArg Subtype.val ((m.onFixed L).apply_symm_apply
    (GaloisPoint.algebraicFixedEquiv F L m.group (rationalCoeffEquiv F m.group z)))

/-- On components with a rational representative this is ordinary extension. -/
theorem fixedEquiv_comparison (q : RationalComponentQuotient H) :
    m.fixedEquiv L (m.comparison q) = rationalComponentBaseChangeToFixed F L H q := by
  apply Subtype.ext
  apply m.onGeometric_injective L
  obtain ⟨y, rfl⟩ := rationalComponentProjection_surjective _ q
  rw [fixedEquiv_spec, comparison_projection, rationalComponentBaseChangeToFixed_val,
    rationalComponentBaseChange_projection, onGeometric_projection,
    ← rationalExtend_eq_baseChangeSectionHom, baseChangeCoeffEquiv_rationalExtend,
    rationalCoeffEquiv_map]
  rfl

end Components.Model

variable {Q : GroupScheme (Spec (CommRingCat.of F))} [CharZero F]
  (hQ : IsConnectedReductive Q) (x : rationalPoints Q)

/-- The stable component group of the full centralizer, via Galois descent. -/
def stableComponentFixedEquiv : StableComponents hQ x ≃*
    rationalComponentFixedSubgroup F (AlgebraicClosure F) (fullCentralizer hQ x).group :=
  (Components.model (fullCentralizer hQ x).group).fixedEquiv (AlgebraicClosure F)

theorem stableComponentFixedEquiv_map (q : RationalComponents hQ x) :
    stableComponentFixedEquiv hQ x (componentMap hQ x q) =
      rationalComponentBaseChangeToFixed F (AlgebraicClosure F) (fullCentralizer hQ x).group q :=
  (Components.model (fullCentralizer hQ x).group).fixedEquiv_comparison (AlgebraicClosure F) q

end Langlands.Stabilization.Geometric.Descent
