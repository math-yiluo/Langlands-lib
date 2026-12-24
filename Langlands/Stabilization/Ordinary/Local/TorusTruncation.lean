import Langlands.Stabilization.Ordinary.Local.TorusValuations

/-! # Retaining finitely many coordinates of a tensor norm -/

open CategoryTheory Langlands.Tate Langlands.Global Langlands.Global.IdeleDensity
open Langlands.ClassFieldTheory.Local
open scoped MonoidalCategory NumberField

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u v

/-- On pure tensor norms only the archimedean components and the finite
components in `S` affect the given homomorphism. -/
def TorusNorm.Supported {F E : Type u} [Field F] [Field E] [NumberField E]
    [Algebra F E] [Fintype (E ≃ₐ[F] E)] {D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)}
    {R : Type v} [AddCommGroup R] (S : Finset (FinitePlace E))
    (b : (adelic D).ρ.invariants →+ R) : Prop :=
  ∀ x : Ideles E, infPart x = 1 → (∀ w ∈ S, coord w x = 1) → ∀ d : D,
    b (normToInvariants (adelic D) (TorusNorm.pure D x d)) = 0

/-- Reproduce the retained coordinates of a rational norm by an adelic norm
with zero valuation tuple at the nonsplit places outside `V`. -/
def TorusTruncationStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (V : Finset (FinitePlace F)) (S : Finset (FinitePlace E)),
    (∀ w ∈ S, w.under (𝓞 F) ∈ V) →
    ∀ (D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E))
      (R : Type v) [AddCommGroup R] (b : (adelic D).ρ.invariants →+ R), Supported S b →
      ∀ y : (unitsRepresentation F E ⊗ D).V, ∃ z : (adelic D).V,
        b (normToInvariants (adelic D) z) =
          b (principal D (normToInvariants (unitsRepresentation F E ⊗ D) y)) ∧
        outsideValues D V (normToInvariants (adelic D) z) = 0

end Langlands.Stabilization.Ordinary.Local
