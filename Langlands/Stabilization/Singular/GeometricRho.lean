import Langlands.Stabilization.Singular.RhoSign
import Langlands.GroupScheme.GaloisPointRational

/-! # The invariant central sign character on geometric points -/

namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Compute the central character on coefficient points using a pinning of the
actual group after scalar extension. -/
def GeometricRho (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω]
    (C : GroupScheme (Spec (CommRingCat.of F)))
    (χ : Subgroup.center (Lie.AffinePoints C Ω) →* ℤˣ) : Prop :=
  ∃ _ : IsAffineHom (baseChanged F Ω C).X.hom,
    ∃ p : SplitPinning (baseChanged F Ω C),
      IsRhoSign p (χ.comp (Subgroup.centerCongr (baseChangeCoeffEquiv F Ω C)).toMonoidHom)

/-- Existence, uniqueness and Galois invariance for the simply connected group,
with compatibility for an embedding of coefficient fields and an isomorphism
of the extended groups. -/
def GeometricRhoStatement : Prop :=
  ∀ {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [CharZero Ω] [IsAlgClosed Ω]
    (C : GroupScheme (Spec (CommRingCat.of F))), IsSimplyConnected C →
    (∃! χ, GeometricRho F Ω C χ) ∧
    ∀ χ, GeometricRho F Ω C χ →
      (∀ (σ : Gal(Ω/F)) (z y : Subgroup.center (Lie.AffinePoints C Ω)),
        Lie.affineMap C σ.toAlgHom z.val = y.val → χ z = χ y) ∧
      ∀ {K M : Type} [Field K] [Field M] [Algebra K M] [Algebra F M] [CharZero M]
        (j : Ω →ₐ[F] M) (D : GroupScheme (Spec (CommRingCat.of K)))
        (E : baseChanged F M C ≅ baseChanged K M D) (ψ : Subgroup.center (Lie.AffinePoints D M) →* ℤˣ),
        GeometricRho K M D ψ → ∀ (z : Subgroup.center (Lie.AffinePoints C Ω))
          (y : Subgroup.center (Lie.AffinePoints D M)),
          baseChangeCoeffEquiv K M D (rationalPoints.map E.hom
            ((baseChangeCoeffEquiv F M C).symm (Lie.affineMap C j z.val))) = y.val → χ z = ψ y

end Langlands.Stabilization.Singular
