import Langlands.Covering.KazhdanPatterson.KPComplexKFiniteJacquetNonzero

/-! # The finite Whittaker coefficient from compact-finite Eisenstein continuation -/

noncomputable section

set_option autoImplicit false

open Filter NumberField Langlands.Global

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

section Reduction

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  [CompactSpace (AdeleQuotient K)] {n r : ℕ} [NeZero n] {A : Type w} [CommGroup A]


/-- The archimedean compact-finite case of the reduction from II.2.3 to II.2.4. -/
theorem kpFiniteWhittakerContinuationKFiniteProperties_of_eisensteinWhittakerOnSections
    [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ)
    (h23 : KPEisensteinWhittakerOnSections D c hOpen hπ hA σ hσ ε
      (kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ))
    (j : KPComplexPlaceLiftFamily D)
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g) :
    KPFiniteWhittakerContinuationKFiniteProperties D c hOpen hπ hA σ hσ ε j := by
  exact kpFiniteWhittakerOnSections_of_eisensteinWhittakerOnSections D c hOpen hπ hA σ hσ ε
    (kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ) (fun _ => inf_le_left)
    IsKPComplexKFiniteFlatFamily (fun _ _ h => h.1)
    exists_kpComplexKFiniteFlatFamily_continuation_ne_zero h23 j hsec

end Reduction

end Langlands.KazhdanPatterson
