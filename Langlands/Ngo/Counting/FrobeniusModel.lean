import Langlands.Ngo.Counting.PeriodicCosets

/-! # Rational and integral points in Frobenius coordinates -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel Function

universe u v

/-- A group with a subgroup of integral points inside a larger group with
Frobenius. The integral subgroup upstairs is stable and has surjective Lang map. -/
def IsFrobeniusModel {H : Type u} [Group H] {G : Type v} [Group G]
    (i : H →* G) (K : Subgroup H) (ρ : G ≃* G) (U : Subgroup G) : Prop :=
  Injective i ∧ (∀ g, ρ g = g ↔ ∃ h, i h = g) ∧
  (∀ h, i h ∈ U ↔ h ∈ K) ∧ (∀ g, ρ g ∈ U ↔ g ∈ U) ∧
  ∀ g ∈ U, ∃ d ∈ U, g * ρ d = d

/-- Frobenius descent, integral reflection and Lang correction in any
integral coordinates on the completed maximal unramified extension. -/
def FrobeniusModelStatement : Prop :=
  ∀ (F E : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [ValuativeRel E]
    [ValuativeExtension F E] (e : CompletedField F ≃ₐ[F] E) (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    let L := CompletedField F
    let σ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    (∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)) →
    ∀ (τ : E ≃ₐ[F] E), (∀ z, e (σ z) = τ (e z)) →
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
        [LocallyOfFiniteType G.X.hom] (N : IntegralModel ↥𝒪[F] F G)
        [GeometricallyConnected N.group.X.hom], N.IsSmooth →
        IsFrobeniusModel (rationalExtend F E G) N.integralPoints
          (rationalConjugate F E G τ) (N.baseChangeValued E).integralPoints

end Langlands.Ngo.Counting
