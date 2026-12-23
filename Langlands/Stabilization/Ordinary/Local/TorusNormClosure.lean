import Langlands.Stabilization.Ordinary.Local.IdeleNormComparison
import Langlands.Stabilization.Ordinary.Local.BoundedApproximation

/-! # Adelic norms in the closure of localized rational points -/

open CategoryTheory Langlands.Tate Langlands.Global Langlands.Global.IdeleDensity
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open Langlands.Global.AdelicFunctoriality.FiniteExtension (SplitsCompletelyAt)
open scoped MonoidalCategory NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u v

namespace TorusNorm

variable {F E : Type u} [Field F] [Field E] [NumberField E] [Algebra F E]
  (D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E))

/-- The diagonal tensor representation on the idèles and cocharacters. -/
abbrev adelic := relativeIdeleRepresentation F E ⊗ D

/-- The principal idèle embedding restricted to invariant tensors. -/
def principal : (unitsRepresentation F E ⊗ D).ρ.invariants →+ (adelic D).ρ.invariants :=
  ((Rep.invariantsFunctor _ _).map (principalIdeleCoefficients F E ⊗ₘ 𝟙 D)).hom.toAddMonoidHom

/-- The pure tensor of an idèle and a cocharacter. -/
def pure (x : Ideles E) (d : D) : (adelic D).V :=
  TensorProduct.tmul IntegralScalar.{u} (M := (relativeIdeleRepresentation F E).V)
    (N := D.V) (Additive.ofMul x) d

/-- Idèles trivial at infinity and `S`, integral units at the other places over
places outside `V` which do not split completely. -/
def away [NumberField F] (V : Finset (FinitePlace F)) (S : Finset (FinitePlace E))
    (x : Ideles E) : Prop :=
  infPart x = 1 ∧ (∀ w ∈ S, coord w x = 1) ∧
    ∀ w : FinitePlace E, w ∉ S → w.under (𝓞 F) ∉ V →
      ¬SplitsCompletelyAt (N := E) (w.under (𝓞 F)) →
      finiteIdeleProjection E w x ∈ (w.adicCompletionIntegers E).units

end TorusNorm

open TorusNorm

/-- Localization of adelic norms lies in the closure of the localized rational
points. The target may retain discrete coordinates for boundedness conditions. -/
def TorusNormClosureStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (V : Finset (FinitePlace F)) (S : Finset (FinitePlace E))
    (D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E))
    (X : Type v) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    (L : (adelic D).ρ.invariants →+ X),
    (∀ d : D, Continuous (fun x : Ideles E => L (normToInvariants (adelic D) (TorusNorm.pure D x d)))) →
    (∀ x : Ideles E, away V S x → ∀ d : D,
      L (normToInvariants (adelic D) (TorusNorm.pure D x d)) = 0) →
    ∀ y : (adelic D).V,
      L (normToInvariants (adelic D) y) ∈ (L.comp (principal D)).range.topologicalClosure

end Langlands.Stabilization.Ordinary.Local
