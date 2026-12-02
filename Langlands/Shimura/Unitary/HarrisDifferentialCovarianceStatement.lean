import Langlands.Shimura.Unitary.HarrisArchimedeanPair

/-! # Covariance of the Harris differential -/

set_option autoImplicit false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The entrywise differential of a representation of the real Harris similitude group
intertwines the adjoint action. -/
def HarrisDifferentialCovarianceStatement : Prop :=
  ∀ (n : ℕ) {I : Type*} [DecidableEq I] (d : I) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (HarrisRealGroup n I d) W)
    (σ : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W),
    IsHarrisDifferential τ σ → ∀ g X w,
      τ g (σ X w) = σ (harrisAd n I d g X) (τ g w)

end Langlands.Shimura
