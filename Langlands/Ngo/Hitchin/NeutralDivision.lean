import Langlands.GroupScheme.HenselianComponents
import Langlands.Ngo.Local.TameTorusQuotient

namespace Langlands.Ngo.Hitchin

open _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.LocalField.TameLaurent Local
open scoped CategoryTheory.MonObj HenselianComponents

universe u v w

/-- Divisibility in the kernel of reduction to components and its consequence
for character evaluation on a tame branch. -/
def NeutralDivisionStatement : Prop :=
  ∀ {R k : Type u} [CommRing R] [HenselianLocalRing R] [Field k] [IsAlgClosed k]
    [Algebra R k], Function.Surjective (algebraMap R k) →
    ∀ (H : CommGroupScheme (Spec (.of R))) [Smooth H.X.hom] [IsAffineHom H.X.hom]
      (x : rationalPoints H.toGrp), reductionComponent k H.toGrp x = 1 →
    (∀ n : ℕ, IsUnit (n : R) → ∃ y : rationalPoints H.toGrp,
      reductionComponent k H.toGrp y = 1 ∧ y ^ n = x) ∧
    ∀ {F : Type v} [Field F] [Algebra (LaurentSeries k) F] [Algebra (PowerSeries k) F]
      [IsScalarTower (PowerSeries k) (LaurentSeries k) F]
      [FiniteDimensional (LaurentSeries k) F]
      {c : Coordinates k F} {ζ : kˣ} {σ : F ≃ₐ[LaurentSeries k] F}
      {M : Type w} [AddCommGroup M] [Module.Free ℤ M]
      {s : Module.End ℤ M} {n : ℕ}, (n : k) ≠ 0 → s ^ n = 1 → IsGenerator c ζ σ →
      ∀ ev : rationalPoints H.toGrp →* (Multiplicative M →* Fˣ),
        (∀ y, ev y ∈ tameTorus s σ) → tameNeutral c s (ev x)

end Langlands.Ngo.Hitchin
