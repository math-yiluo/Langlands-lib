import Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationInputs

/-!
# Infinitesimal character on compact-finite Kazhdan–Patterson sections

This module restricts `KPEisensteinCenterCharacterStatement` to sections finite under the
preimage of the standard archimedean compact subgroup.
-/

noncomputable section

universe u w

open Filter Set Topology
open CategoryTheory AlgebraicGeometry
open Langlands.Analysis.Meromorphic Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover (IsInfiniteSubgroupFinite)
open Langlands.GeneralLinear Langlands.Global NumberField
open scoped Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- The infinitesimal character of the continued Kazhdan–Patterson Eisenstein series for
sections finite under the preimage of the standard archimedean compact subgroup. For each
central element `z`, one entire function `χ` gives the eigenvalue at every parameter in `U`
for all such sections. -/
def KPEisensteinCenterCharacterKFiniteStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x)
    (ε : A →* ℂˣ) (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
      letI := D.adelicTopology
      ∀ z : ArchimedeanGL.EnvelopingCenter K r, ∃ χ : (Fin r → ℂ) → ℂ, Differentiable ℂ χ ∧
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
          IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f →
          ∀ ν ∈ U, envelopingDerivative (kpNumberFieldAdelicProjection D)
              (ArchimedeanGL.centerInclusion K r z) (Eis ν f) =
            fun g => χ ν * Eis ν f g

/-- The center-character statement for all smooth sections of finite level implies its
restriction to the compact-finite sections. -/
theorem kpEisensteinCenterCharacterKFinite_of_centerCharacter
    (h : KPEisensteinCenterCharacterStatement.{u, w}) :
    KPEisensteinCenterCharacterKFiniteStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hDom hMer z
  obtain ⟨χ, hχ, haction⟩ := h K n r A D c hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hDom hMer z
  exact ⟨χ, hχ, fun f hf _ => haction f hf⟩

end Langlands.KazhdanPatterson
