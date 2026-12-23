import Langlands.Stabilization.Ordinary.Local.TorusNormClosure
import Mathlib.Analysis.Complex.Basic

/-! # Vanishing from three local insertions into the idèles -/

open CategoryTheory Langlands.Tate Langlands.Global
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open scoped MonoidalCategory NumberField

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

namespace TorusNorm

variable {F E : Type u} [Field F] [Field E] [NumberField E] [Algebra F E]
  {M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)}

/-- Insert a local invariant tensor and keep its cocharacter coordinate. -/
def insertTensor (D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E))
    (f : M ⟶ relativeIdeleRepresentation F E) :
    (M ⊗ D).ρ.invariants →+ (adelic D).ρ.invariants :=
  ((Rep.invariantsFunctor _ _).map (f ⊗ₘ 𝟙 D)).hom.toAddMonoidHom

/-- Push a degree-two class to the idèle classes through an insertion. -/
def classImage (f : M ⟶ relativeIdeleRepresentation F E) (a : groupCohomology M 2) :=
  (groupCohomology.functor _ _ 2).map (f ≫ ideleQuotientCoefficients F E) a

end TorusNorm

open TorusNorm

/-- An idèlic criterion for vanishing on the common regular locus at three places. -/
def TorusNormVanishingStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (V : Finset (FinitePlace F)) (S : Finset (FinitePlace E))
    (M D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) [Module.Free IntegralScalar.{u} D]
    (a : groupCohomology M 2), IsTateClass M a →
    ∀ (f g h : M ⟶ relativeIdeleRepresentation F E),
      classImage f a = classImage g a → classImage f a = classImage h a →
      ∀ (T : Type v) (R : Type w) [AddCommGroup T] [AddCommGroup R]
        [TopologicalSpace T] [TopologicalSpace R] [IsTopologicalAddGroup T] [IsTopologicalAddGroup R]
        (L : (adelic D).ρ.invariants →+ T × T × T × R),
        (∀ d : D, Continuous (fun x : Ideles E =>
          L (normToInvariants (adelic D) (TorusNorm.pure D x d)))) →
        (∀ x : Ideles E, away V S x → ∀ d : D,
          L (normToInvariants (adelic D) (TorusNorm.pure D x d)) = 0) →
        (∀ t : T, ∃ x : (M ⊗ D).ρ.invariants,
          L (insertTensor D f x) = (t, 0, 0, 0) ∧
          L (insertTensor D g x) = (0, t, 0, 0) ∧
          L (insertTensor D h x) = (0, 0, t, 0)) →
        ∀ (A : Set T) (B : Set R), IsOpen A → Dense A → (∀ x ∈ A, -x ∈ A) → IsOpen B →
          (∃ p ∈ (L.comp (principal D)).range.topologicalClosure, p.2.2.2 ∈ B) →
          ∀ (e : T → ℂ) (c : R → ℂ), ContinuousOn e A → ContinuousOn c B →
            (∀ x ∈ A, e x + e (-x) = 0) →
            (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ r ∈ B,
              (x, y, z, r) ∈ (L.comp (principal D)).range → e x + e y + e z + c r = 0) →
            ∀ x ∈ A, e x = 0

end Langlands.Stabilization.Ordinary.Local
