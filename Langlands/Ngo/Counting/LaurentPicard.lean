import Langlands.Ngo.Counting.PicardTransport
import Langlands.Ngo.Counting.NeutralPicard
import Langlands.Ngo.Counting.CompletedLang
import Langlands.Galois.Local.UnramifiedLaurentField

/-! # The local Picard quotient in Laurent coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel
attribute [local instance] Langlands.Henniart.Laumon.laurentSeriesAlgebra
attribute [local instance] Langlands.Henniart.Laumon.laurentSeries_valuativeExtension

universe u

/-- The power series disc as the spectrum of the Laurent valuation ring. -/
def laurentDiscIso (K : Type u) [Field K] :
    Spec (CommRingCat.of (PowerSeries K)) ≅ Spec (CommRingCat.of ↥𝒪[LaurentSeries K]) :=
  Scheme.Spec.mapIso (LocalField.Laurent.powerSeriesEquivIntegers K).toCommRingCatIso.symm.op

/-- Transport on representatives, intertwining the two specified actions. -/
def EquivariantPicardTransport {F L E : Type u} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] [ValuativeRel F] [ValuativeRel L] [ValuativeRel E]
    [ValuativeExtension F L] [ValuativeExtension F E]
    {J : CommGroupScheme (Spec (CommRingCat.of F))} (M : IntegralModel ↥𝒪[F] F J.toGrp)
    (e : L ≃ₐ[F] E) (σ : L ≃ₐ[F] L) (τ : E ≃ₐ[F] E)
    (hσ : ∀ z, σ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
    (hτ : ∀ z, τ z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[E] E))
    (q : PicardPoints M L ≃* PicardPoints M E) : Prop :=
  MatchesTransport M e q ∧ ∀ x, q (picardAut M L σ hσ x) = picardAut M E τ hτ (q x)

set_option maxHeartbeats 700000 in
/-- A common change of coefficients works for every model, including the
projection to the neutral model of a torus. -/
def TransportsNeutralProjection {F L E : Type u} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] [ValuativeRel F] [ValuativeRel L] [ValuativeRel E]
    [ValuativeExtension F L] [ValuativeExtension F E] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (e : L ≃ₐ[F] E) (σ : L ≃ₐ[F] L) (τ : E ≃ₐ[F] E)
    (hσ : ∀ z, σ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
    (hτ : ∀ z, τ z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[E] E)) :
    Prop :=
  ∀ {J : CommGroupScheme (Spec (CommRingCat.of F))} (M : IntegralModel ↥𝒪[F] F J.toGrp),
    ∃ q, EquivariantPicardTransport M e σ τ hσ hτ q ∧
      ∀ (D : IntegralModel.BoundedTorusModel J) [GeometricallyConnected M.group.X.hom]
        (hM : M.IsSmooth),
        ∃ r, EquivariantPicardTransport D.neutral e σ τ hσ hτ r ∧
          ∀ x, r (neutralProjection M D hM L x) = neutralProjection M D hM E (q x)

set_option maxHeartbeats 700000 in
/-- Laurent expansion carries the geometric action to coefficientwise geometric
Frobenius and transports the projection onto the neutral quotient. -/
def LaurentPicardStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K] [IsAlgClosure k K],
    let F := LaurentSeries k
    let L := CompletedField F
    let E := LaurentSeries K
    (Spec.algebraMap (PowerSeries K) E ≫ (laurentDiscIso K).hom = Spec.algebraMap ↥𝒪[E] E) ∧
    ∃ e : L ≃ₐ[F] E,
      (∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)) ∧
      ∀ (Fr : Gal(SeparableClosure F/F)),
        LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
          Galois.FiniteField.geometricFrobenius 𝓀[F] →
        let σ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
        ∃ (τ : E ≃ₐ[F] E)
          (hσ : ∀ z, σ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
          (hτ : ∀ z, τ z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[E] E)),
          (∀ z, e (σ z) = τ (e z)) ∧
          (∀ z n, (τ z).coeff n = Galois.FiniteField.geometric k K (z.coeff n)) ∧
          TransportsNeutralProjection e σ τ hσ hτ

end Langlands.Ngo.Counting
