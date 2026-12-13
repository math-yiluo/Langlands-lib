import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussCompletedWhittaker
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerContinuationKFiniteStatement

noncomputable section

set_option autoImplicit false

open Filter Set Topology
open Langlands.Analysis.Meromorphic Langlands.Covering.GenuineAutomorphic Langlands.Global
open Langlands.GeneralLinear Langlands.Automorphic
open scoped Manifold NNReal NumberField

namespace Langlands.KazhdanPatterson

open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (FinitePlace K)} {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
variable {D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A}
variable {c : ℤ}

local notation "P" => Fin 2 → ℂ
local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K
local notation "‖" x "‖ᵢ" => (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)

private theorem rankTwo_lt {i j : Fin 2} (h : i < j) : i = 0 ∧ j = 1 := by
  constructor <;> apply Fin.ext <;> omega

private theorem forall_rankTwo_positive_root {p : Fin 2 → Fin 2 → Prop} :
    (∀ i j : Fin 2, i < j → p i j) ↔ p 0 1 := by
  constructor
  · exact fun h => h 0 1 (by decide)
  · intro h i j hij
    obtain ⟨rfl, rfl⟩ := rankTwo_lt hij
    exact h

section Continuation

variable [CompactSpace (AdeleQuotient K)]
variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
variable [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
variable {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
variable {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
variable {hA : ∀ a : A, a ^ n = 1} {ρ : RationalGL K 2 →* D.cocycle.Extension}
variable {hρ : ∀ γ, kpNumberFieldAdelicProjection D (ρ γ) = AdelicGL.rational K 2 γ}
variable {ε : A →* ℂˣ}
open Langlands.Covering.CentralCover (IsInfiniteSubgroupFinite)

/-- The rank-two section space for the compact-finite form of Theorem II.2.3. -/
def kpRankTwoGaussCompactSections (c : ℤ) (hOpen : ∀ᶠ v in cofinite,
    IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (ρ : RationalGL K 2 →* D.cocycle.Extension)
    (hρ : ∀ γ, kpNumberFieldAdelicProjection D (ρ γ) = AdelicGL.rational K 2 γ)
    (ω : kpPowerCenterPreimage D c →* ℂˣ) : Set (D.cocycle.Extension → ℂ) :=
  {f ∈ kpEisensteinSections D c ρ hOpen hπ hA hρ ω |
    IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K 2) f}

local notation "Sections" => kpRankTwoGaussCompactSections c hOpen hπ hA ρ hρ
local notation "Whittaker" => kpRankTwoWhittakerAtOne hOpen hπ hA ρ hρ

/-- The compact-finite form of Theorem II.2.3 gives the meromorphic comparison and the control at the origin
when the completed coefficient times `H` equals the Gauss series times `M` on
the convergence chamber. Both factors are entire and `M` is nonzero at the origin.
The exceptional limit uses a residue of the given Eisenstein family. -/
theorem hasKPRankTwoGaussLocalComparison_of_completedWhittakerKFinite
    [IsPrincipalIdealRing R[K, S]]
    (hcont : KPEisensteinWhittakerContinuationKFiniteProperties D c hOpen hπ hA ρ hρ ε)
    {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K}
    (hχ : φ.IsHeckeExtension χ) {σ : ℝ} (hφ : φ.HasAbsoluteExponent σ)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin 2 → ℝ}
    (hω : IsKPEisensteinCharacter D c ρ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hroot : IsKPRootPowerHeckeCharacter D c ω 0 1 (kpGaussRootCharacter n χ))
    {Λ : ℂ → ℂ} (hΛ : (kpGaussRootCharacter n χ).IsCompletedLFunction Λ)
    {Eis : P → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ} {U : Set P}
    (hEis : ∀ ν : P, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ Sections ω, ∀ F : P → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D ρ (F ν))
    (hEismero : ∀ f ∈ Sections ω, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, P) (fun ν => Eis ν f g) U)
    {ψ : AddChar (Adeles K) Circle} (hψ : Continuous ψ)
    (hψrat : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψne : ∃ x, ψ x ≠ 1)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ Sections ω)
    (hθ : IsKPAdelicExceptionalCharacter D c ω →
      ∃ θ, IsKPExceptionalResidue D (Sections ω) (fun _ _ => Λ) Eis U θ)
    {G : ℂ → ℂ} {H M : P → ℂ} (hH : Differentiable ℂ H)
    (hM : Differentiable ℂ M) (hM₀ : M 0 ≠ 0)
    (hcompare : ∀ ν ∈ kpRankTwoCompletedWhittakerDomain n Λ U,
      IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        H ν * kpRankTwoCompletedWhittaker n Λ (fun ν => Whittaker ψ (Eis ν f)) ν =
          M ν * G (kpRankTwoRootGap ν)) :
    HasKPRankTwoGaussLocalComparison G σ
      (kpGaussRootCharacter n χ = HeckeCharacter.normPower K 1) := by
  obtain ⟨⟨hW, hregular⟩, hlimit⟩ := hcont ω l hω hl (fun _ _ => kpGaussRootCharacter n χ)
    (forall_rankTwo_positive_root.mpr hroot) (fun _ _ => Λ) (fun _ _ _ => hΛ)
    Eis U hEis hEismero ψ hψ hψrat hψne f hf
  refine hasKPRankTwoGaussLocalComparison_of_rankTwoControl
    hχ hφ hl hroot hΛ hW hH hM hM₀ hcompare ?_ ?_
  · intro hlorder hne
    have hlorder' : ∀ i j : Fin 2, i < j → l j + ((0 : P) j).re ≤ l i + ((0 : P) i).re :=
      forall_rankTwo_positive_root.mpr (by simpa using hlorder)
    have hne' : ∀ i j : Fin 2, i < j → ¬ ∀ x : Ideles K,
        ((kpGaussRootCharacter n χ).onIdeles x : ℂ) *
          ‖x‖ᵢ ^ ((n : ℂ) * ((0 : P) i - (0 : P) j)) = ‖x‖ᵢ :=
      forall_rankTwo_positive_root.mpr (by simpa using hne)
    obtain ⟨B, hB, g, hg, heq⟩ := hregular 0 hlorder' hne'
    refine ⟨B, hB, g, hg, fun ν hν => ?_⟩
    simpa only [kpRankTwo_positive_roots, Finset.prod_singleton, kpRankTwoWhittakerAtOne,
      kpRankTwoCompletedWhittaker, kpRankTwoRootGap, LinearMap.sub_apply, LinearMap.proj_apply] using
      heq ν ⟨hν.1, hν.2.1⟩ (forall_rankTwo_positive_root.mpr hν.2.2.2)
  · intro hex
    obtain ⟨θ, hθ⟩ := hθ hex
    obtain ⟨a, _, _, hL⟩ := hlimit hex θ hθ
    refine ⟨(a : ℂ) * Whittaker ψ (θ f), ?_⟩
    simpa only [kpRankTwo_positive_roots, Finset.prod_singleton, kpRankTwoWhittakerAtOne,
      kpRankTwoCompletedWhittaker, kpRankTwoCompletedWhittakerDomain, kpRankTwoRootGap, LinearMap.sub_apply,
      LinearMap.proj_apply, forall_rankTwo_positive_root] using hL

end Continuation

end Langlands.KazhdanPatterson
