import Langlands.Stabilization.Singular.SignModel
import Langlands.GroupScheme.GaloisPointRationalTower

/-! # Restriction of the adjoint twisting class -/

noncomputable section
namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Extend the geometric coefficients and then apply a morphism over the new base. -/
def signExtend {F Ω K M : Type} [Field F] [Field Ω] [Field K] [Field M]
    [Algebra F Ω] [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M]
    {C : GroupScheme (Spec (CommRingCat.of F))} {D : GroupScheme (Spec (CommRingCat.of K))}
    (j : Ω →ₐ[F] M) (f : baseChanged F K C ⟶ D) :
    Lie.AffinePoints C Ω →* Lie.AffinePoints D M :=
  ((baseChanged F K C).affinePointsTarget f (CommAlgCat.of K M)).comp
    ((coefficientBaseChangeEquiv F K M C).symm.toMonoidHom.comp (Lie.affineMap C j))

/-- The discrepancy attached to any local choice differs from the restricted
original discrepancy by transport through a rational isomorphism and a coboundary. -/
def SignDiscrepancyRestrictionStatement : Prop :=
  ∀ (F Ω K M : Type) [Field F] [Field Ω] [Field K] [Field M]
    [Algebra F Ω] [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M]
    [CharZero K] [IsAlgClosure K M]
    (j : Ω →ₐ[F] M) (φ : Gal(M/K) →ₜ* Gal(Ω/F)),
    (∀ (σ : Gal(M/K)) (x : Ω), σ (j x) = j (φ σ x)) →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) (H : GroupScheme (Spec (CommRingCat.of K))),
    (baseChanged F K G ≅ H) → ∀ (d : QuasiSplitInnerForm G) (l : d.carrier →ₐ[F] Ω)
      (c : QuasiSplitInnerForm H) (r : c.carrier →ₐ[K] M),
      ∃ (i : baseChanged F K d.adjoint ≅ c.adjoint) (b : Lie.AffinePoints c.adjoint M),
        ∀ σ, signDiscrepancy c r σ = b⁻¹ * signExtend j i.hom (signDiscrepancy d l (φ σ)) *
          signAction K M c.adjoint σ b

end Langlands.Stabilization.Singular
