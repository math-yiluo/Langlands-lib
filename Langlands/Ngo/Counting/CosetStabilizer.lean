import Langlands.Ngo.Counting.CompletedLang

/-! # Torsion stabilizers on integral cosets -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel Function

universe u v w

set_option maxHeartbeats 900000 in
/-- A closed subgroup acts on a set mapping equivariantly to integral cosets
of the ambient group. If the action factors through a quotient killing the
integral subgroup, all stabilizers in that quotient are torsion. -/
def CosetStabilizerStatement : Prop :=
  ∀ (F E : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [ValuativeRel E]
    [ValuativeExtension F E] (e : CompletedField F ≃ₐ[F] E) (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    let L := CompletedField F
    let σ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    (∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)) →
    ∀ (τ : E ≃ₐ[F] E), (∀ z, e (σ z) = τ (e z)) →
    ∀ (T G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left] [IsAffine G.X.left]
      [LocallyOfFiniteType T.X.hom] [LocallyOfFiniteType G.X.hom] (f : T ⟶ G)
      [IsClosedImmersion f.hom.hom.left] (M : IntegralModel ↥𝒪[F] F T) (N : IntegralModel ↥𝒪[F] F G)
      [GeometricallyConnected M.group.X.hom] [GeometricallyConnected N.group.X.hom],
      M.IsSmooth → N.IsSmooth →
      let t := rationalPoints.map ((GroupScheme.baseChange (baseMap F E)).map f)
      let U := (N.baseChangeValued E).integralPoints
      ∀ (P : Type v) [Group P] (κ : rationalPoints (baseChanged F E T) →* P),
        Surjective κ → (∀ a ∈ (M.baseChangeValued E).integralPoints, κ a = 1) →
        ∀ (X : Type w) [MulAction P X] (D : X → rationalPoints (baseChanged F E G) ⧸ U),
          (∀ a m, D (κ a • m) = t a • D m) →
          ∀ (m : X) (p : P), p • m = m → IsOfFinOrder p

end Langlands.Ngo.Counting
