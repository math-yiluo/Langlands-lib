import Langlands.Stabilization.Coefficient.Centre
import Langlands.Endoscopy.LocalDuality.FixedDualPullbackContinuity
import Langlands.Cohomology.Profinite.Cup.Corestriction

/-! # Transport of the two factors in the dual-centre formula -/

namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory Endoscopy.LocalDuality Coefficient ProfiniteCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- An equivalence of character modules identifies the fixed components and the
localization kernels by pullback, and preserves the relative Tamagawa factor. -/
def CentreTransportStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M N : Type) [AddCommGroup M] [AddCommGroup N]
    (ρ : Representation ℤ Gal(AlgebraicClosure F/F) M)
    (τ : Representation ℤ Gal(AlgebraicClosure F/F) N)
    (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)))
    (hτ : IsOpen (τ.ker : Set Gal(AlgebraicClosure F/F))) (L : ρ.Equiv τ),
    letI := centreRep_smooth ρ hρ
    letI := centreRep_smooth τ hτ
    (∃ e : Components τ ≃* Components ρ, ∀ z : fixedDual τ,
      e (component τ z) = component ρ (fixedDualPullback L.toIntertwiningMap z)) ∧
    (∃ (c : centreRep τ ≅ centreRep ρ) (e : ↥(kerOne τ hτ) ≃+ ↥(kerOne ρ hρ)),
      (∀ z : N →ₗ[ℤ] Additive ℂˣ, c.hom z = z.comp L.toIntertwiningMap.toLinearMap) ∧
      ∀ a, (e a).val = coeffMap c.hom 1 a.val) ∧
    tauOne τ hτ = tauOne ρ hρ

end Langlands.Stabilization.Singular
