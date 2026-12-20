import Langlands.Ngo.Counting.LaurentPicard
import Langlands.Ngo.Counting.PicardTransportProof
import Langlands.Ngo.Counting.CompletedLangProof
import Langlands.Galois.Local.UnramifiedLaurentFieldProof
import Langlands.Galois.Local.SeparableUnramifiedCompletedValuationProof

/-! # Compatibility of Laurent expansion with the neutral projection -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel

universe u

set_option maxHeartbeats 900000 in
private theorem transportNeutral {F L E : Type u} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] [ValuativeRel F] [ValuativeRel L] [ValuativeRel E]
    [ValuativeExtension F L] [ValuativeExtension F E] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (e : L ≃ₐ[F] E) (σ : L ≃ₐ[F] L) (τ : E ≃ₐ[F] E)
    (he : ∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
    (h : ∀ z, e (σ z) = τ (e z))
    (hσ : ∀ z, σ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
    (hτ : ∀ z, τ z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[E] E)) :
    TransportsNeutralProjection e σ τ hσ hτ := by
  intro J M
  obtain ⟨_, _, q, hq, _, hqa, hnat⟩ := picardTransport M e he
  refine ⟨q, ⟨hq, hqa σ τ h hσ hτ⟩, ?_⟩
  intro D _ hM
  obtain ⟨_, _, r, hr, _, hra, _⟩ := picardTransport D.neutral e he
  refine ⟨r, ⟨hr, hra σ τ h hσ hτ⟩, ?_⟩
  exact hnat D.neutral (neutralProjection M D hM L) (neutralProjection M D hM E)
    (neutralProjection_class M D hM L) (neutralProjection_class M D hM E) r hr

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel
attribute [local instance] Langlands.Henniart.Laumon.laurentSeriesAlgebra
attribute [local instance] Langlands.Henniart.Laumon.laurentSeries_valuativeExtension

private theorem laurentDisc_generic (K : Type u) [Field K] :
    Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ (laurentDiscIso K).hom =
      Spec.algebraMap ↥𝒪[LaurentSeries K] (LaurentSeries K) := by
  let i := LocalField.Laurent.powerSeriesEquivIntegers K
  change Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫
    Spec.map i.toCommRingCatIso.inv = _
  rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
  congr 1
  ext x : 2
  obtain ⟨y, rfl⟩ := i.surjective x
  change algebraMap (PowerSeries K) (LaurentSeries K) (i.symm (i y)) =
    algebraMap ↥𝒪[LaurentSeries K] (LaurentSeries K) (i y)
  rw [i.symm_apply_apply]
  rfl

set_option maxHeartbeats 800000 in
private theorem conjugateTransport {F L E : Type u} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] [ValuativeRel F] [ValuativeRel L] [ValuativeRel E]
    [ValuativeExtension F L] [ValuativeExtension F E] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (e : L ≃ₐ[F] E) (σ : L ≃ₐ[F] L)
    (he : ∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
    (hσ : ∀ z, σ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
    (P : E → E → Prop) (hp : ∀ x, P (e x) (e (σ x))) :
    ∃ (τ : E ≃ₐ[F] E)
      (hσ : ∀ z, σ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
      (hτ : ∀ z, τ z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[E] E)),
      (∀ z, e (σ z) = τ (e z)) ∧ (∀ z, P z (τ z)) ∧
      TransportsNeutralProjection e σ τ hσ hτ := by
  let τ : E ≃ₐ[F] E := (e.symm.trans σ).trans e
  have h (z : L) : e (σ z) = τ (e z) := by simp [τ]
  have hτ (z : E) : τ z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔
      z ∈ Set.range (algebraMap ↥𝒪[E] E) := by
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [← h, he, he]
    exact hσ x
  refine ⟨τ, hσ, hτ, h, ?_, transportNeutral e σ τ he h hσ hτ⟩
  intro z
  obtain ⟨x, rfl⟩ := e.surjective z
  rw [← h]
  exact hp x

set_option maxHeartbeats 1000000 in
/-- Laurent coordinates respect the generic point, geometric Frobenius and the
neutral quotient for every bounded torus model. -/
theorem laurentPicard : LaurentPicardStatement.{u} := by
  intro k K _ _ _ _ _ F L E
  obtain ⟨e, he, _, hg⟩ := unramifiedLaurentField k K
  refine ⟨laurentDisc_generic K, e, he, ?_⟩
  intro Fr hFr σ
  have hσ := completedFieldAut_integer F (Fr.restrictNormal (inertiaFixedField F))
  have hgeo : σ = (completedFieldArithmeticFrobenius F)⁻¹ := completed_geometric F Fr hFr
  refine conjugateTransport e σ he hσ
    (fun z w => ∀ n, w.coeff n = Galois.FiniteField.geometric k K (z.coeff n)) ?_
  intro x n
  rw [hgeo]
  exact hg x n

end Langlands.Ngo.Counting
