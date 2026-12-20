import Langlands.Ngo.Counting.CompletedLang

/-! # Periodic representatives of unramified cosets -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel Function

universe u v

/-- Every left coset of the subgroup contains a periodic point. -/
def HasPeriodicRepresentatives {G : Type u} [Group G] (ρ : G ≃* G) (U : Subgroup G) : Prop :=
  ∀ g : G, ∃ h : G, g⁻¹ * h ∈ U ∧ ∃ n : ℕ, 0 < n ∧ ρ^[n] h = h

set_option maxHeartbeats 900000 in
/-- Geometric Frobenius on the completed unramified field in arbitrary
integral coordinates. Every integral coset of a smooth geometrically connected
model has a periodic representative, and the same periodicity holds on any
set embedded equivariantly into these cosets. -/
def PeriodicCosetsStatement : Prop :=
  ∀ (F E : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [ValuativeRel E]
    [ValuativeExtension F E] (e : CompletedField F ≃ₐ[F] E) (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    let L := CompletedField F
    let σ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    (∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)) →
    ∀ (τ : E ≃ₐ[F] E), (∀ z, e (σ z) = τ (e z)) →
      (∀ z : E, τ z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[E] E)) ∧
      (∀ z : E, τ z = z → z ∈ Set.range (algebraMap F E)) ∧
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
        [LocallyOfFiniteType G.X.hom] (N : IntegralModel ↥𝒪[F] F G)
        [GeometricallyConnected N.group.X.hom], N.IsSmooth →
        let ρ := rationalConjugate F E G τ
        let U := (N.baseChangeValued E).integralPoints
        HasPeriodicRepresentatives ρ U ∧
        ∀ (X : Type v) (δ : X → X) (D : X → rationalPoints (baseChanged F E G) ⧸ U),
          Injective D → (∀ m g, D m = QuotientGroup.mk g → D (δ m) = QuotientGroup.mk (ρ g)) →
          ∀ m, ∃ n : ℕ, 0 < n ∧ δ^[n] m = m

end Langlands.Ngo.Counting
