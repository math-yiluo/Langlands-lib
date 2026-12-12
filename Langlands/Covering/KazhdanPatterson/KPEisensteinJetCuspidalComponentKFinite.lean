import Langlands.Covering.KazhdanPatterson.KPEisensteinCuspidalComponentReduction
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance

/-! # Cuspidal components of Kazhdan–Patterson Eisenstein jets of compact-finite sections -/

noncomputable section

universe u w

namespace Langlands.KazhdanPatterson

open Filter Set Langlands.Global Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear NumberField
open Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

set_option autoImplicit false

/-- The jets of a holomorphic regularization of the continued Kazhdan–Patterson Eisenstein
series of a compact-finite section have vanishing cuspidal components along every standard
block parabolic subgroup other than the Borel subgroup. This is
`KPEisensteinJetCuspidalComponentStatement` with compact-finiteness of the chosen section. -/
def KPEisensteinJetCuspidalComponentKFiniteStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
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
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f →
      ∀ (W : Set (Fin r → ℂ)) (d : (Fin r → ℂ) → ℂ)
        (G : (Fin r → ℂ) → D.cocycle.Extension → ℂ),
        IsOpen W → DifferentiableOn ℂ d W →
        (∀ g : D.cocycle.Extension, DifferentiableOn ℂ (fun ν => G ν g) W) →
        (∀ g : D.cocycle.Extension, ∀ ν ∈ W ∩ U, d ν * Eis ν f g = G ν g) →
        (∀ ν ∈ W, ∀ (e : Fin r → ℂ) (j : ℕ),
          IsKPSmoothMetaplecticForm D σ ε (lineJet G ν e j)) →
        ∀ ν ∈ W, ∀ (e : Fin r → ℂ) (j : ℕ) (P : BlockShape r), P ≠ BlockShape.singletons r →
          KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P (lineJet G ν e j)

/-- The all-smooth jet statement implies its restriction to compact-finite sections. -/
theorem kpEisensteinJetCuspidalComponentKFinite_of_cuspidalComponent
    (h : KPEisensteinJetCuspidalComponentStatement.{u, w}) :
    KPEisensteinJetCuspidalComponentKFiniteStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hdom hmer f hf _
  exact h K n r A D c hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hdom hmer f hf

end Langlands.KazhdanPatterson
