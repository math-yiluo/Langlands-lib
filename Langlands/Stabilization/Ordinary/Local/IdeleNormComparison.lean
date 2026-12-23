import Langlands.ClassFieldTheory.Global.IdeleCoefficientSequence
import Langlands.Cohomology.Tate.FreeTensorCupStatement

/-! # Comparison of two local maps modulo rational points and adelic norms -/

open CategoryTheory Langlands.Tate
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open scoped MonoidalCategory

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- Equal pushforwards of a Tate class to the idèle classes give equal maps on
invariant tensors modulo principal tensors and the Galois norm. -/
def IdeleNormComparisonStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (A D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) [Module.Free IntegralScalar.{u} D]
    (a : groupCohomology A 2), IsTateClass A a →
    ∀ (f g : A ⟶ relativeIdeleRepresentation F E),
      (groupCohomology.functor _ _ 2).map (f ≫ ideleQuotientCoefficients F E) a =
        (groupCohomology.functor _ _ 2).map (g ≫ ideleQuotientCoefficients F E) a →
      ∀ x : (A ⊗ D).ρ.invariants,
        ∃ (z : (unitsRepresentation F E ⊗ D).ρ.invariants)
          (y : (relativeIdeleRepresentation F E ⊗ D).V),
          (f ⊗ₘ 𝟙 D).hom x.val - (g ⊗ₘ 𝟙 D).hom x.val =
            (principalIdeleCoefficients F E ⊗ₘ 𝟙 D).hom z.val +
              (relativeIdeleRepresentation F E ⊗ D).ρ.norm y

end Langlands.Stabilization.Ordinary.Local
