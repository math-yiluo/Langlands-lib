import Langlands.Stabilization.Singular.ReferenceTwist

/-! # Transporter representatives for two rational reference elements -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Singular

open GroupScheme Global Elliptic Endoscopy Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

section

variable {F : Type} [Field F] [NumberField F]
  {I I' : GroupScheme (Spec (CommRingCat.of F))} (φ : InnerIdentification I I')

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "act" => TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F)

/-- The geometric isomorphism on points over the geometric adeles. -/
def onGeometricAdeles : OverAdeles F I ≃* OverAdeles F I' :=
  φ.ψ.toFun ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft :
      AlgebraicClosure F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F)).op)

/-- In the second coordinates the action on the first group is twisted by
an actual cocycle with diagonal values. -/
def IsDiagonalTwist (b : Γ → OverAdeles F I') : Prop :=
  IsLocallyConstant b ∧ (∀ σ, b σ ∈ (geometricDiagonal F I').range) ∧
  (∀ σ τ, b (σ * τ) = b σ * act I' σ (b τ)) ∧
  ∀ σ t, onGeometricAdeles φ (act I σ t) = b σ * act I' σ (onGeometricAdeles φ t) * (b σ)⁻¹

/-- Untwisting the first quotient cocycle in the second coordinates. -/
def TwistRelated (b : Γ → OverAdeles F I')
    (z : TwistedConjugacy.Cocycle Γ (AdelicCentreQuotient F I))
    (z' : TwistedConjugacy.Cocycle Γ (AdelicCentreQuotient F I')) : Prop :=
  ∀ σ, ∃ t, centreProjection F I t = z.val σ ∧
    centreProjection F I' (onGeometricAdeles φ t * b σ) = z'.val σ

end

/-- The representatives of the two transporter classes can be chosen to
satisfy the relation in §§2.7–8. -/
def ReferenceCocyclesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G) (s : r.Reference) p (φ : InnerIdentification r.I s.I),
    s.Carries p → s.Restricts p φ → s.Discrepancy p φ → ∀ γA, r.InClass γA →
    s.datum.InClass γA ∧ ∃ b, IsDiagonalTwist φ b ∧
      ∃ (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (AdelicCentreQuotient F r.I))
        (z' : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (AdelicCentreQuotient F s.I))
        (hz : IsLocallyConstant z.val) (hz' : IsLocallyConstant z'.val),
        r.HasClass γA (lcClass z hz) ∧ s.datum.HasClass γA (lcClass z' hz') ∧ TwistRelated φ b z z'

end Langlands.Stabilization.Singular
