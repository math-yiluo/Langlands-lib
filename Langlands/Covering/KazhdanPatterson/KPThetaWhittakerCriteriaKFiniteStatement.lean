import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaStatement
import Langlands.Covering.KazhdanPatterson.KPCoverBorelAutomorphy

/-!
# Whittaker criteria for compact-finite sections

The compact-finite version of Kazhdan and Patterson, Theorem II.2.5 (p. 122), uses the section
space of `KPExceptionalResidueKFiniteProperties`. Restricting the analytic hypotheses to this
space and forgetting compact-finiteness of the resulting witness gives the original criteria.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

variable [CompactSpace (AdeleQuotient K)]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)

/-- The nonvanishing and finite-place dimension criteria with the chamber identity,
meromorphy, residue limits and nonvanishing witness taken on compact-finite sections. -/
def KPThetaWhittakerCriteriaKFiniteProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin (r + 1) → ℝ),
    IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
    IsKPAdelicExceptionalCharacter D₀ c ω →
    ∀ χ : Fin (r + 1) → Fin (r + 1) → HeckeCharacter K,
      (∀ i j : Fin (r + 1), i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j)) →
    ∀ Λ : Fin (r + 1) → Fin (r + 1) → ℂ → ℂ,
      (∀ i j : Fin (r + 1), i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : (Fin (r + 1) → ℂ) → ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ)
      (U : Set (Fin (r + 1) → ℂ)),
      (∀ ν : Fin (r + 1) → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ F : (Fin (r + 1) → ℂ) → (D₀).cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D₀) f F →
          Eis ν f = kpEisensteinSeries D₀ σ (F ν)) →
      (∀ f ∈ kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ g : (D₀).cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin (r + 1) → ℂ) (fun ν => Eis ν f g) U) →
    ∀ θ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ,
      IsKPExceptionalResidue D₀ (kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ
        (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω) Λ Eis U θ →
    ((∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
        KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (0 < ·)) →
      ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
        (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
        ∃ f₀ ∈ kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
          (letI := (D₀).adelicTopology
           borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ
              (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ) ψ
              (θ f₀)) ≠ 0) ∧
    ((∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
        KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· = 1)) →
      ∀ v : HeightOneSpectrum (𝓞 K),
        KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· = 1))

end Properties

/-- The compact-finite Whittaker criteria on the Hilbert-symbol cover with its rational lift. -/
def KPThetaWhittakerCriteriaKFiniteStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection (r + 1) K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    (hOpen : ∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v)))
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε),
    KPThetaWhittakerCriteriaKFiniteProperties hζ c hc ρ hJ s hs ε hε hOpen hπ
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)

/-- Restriction to compact-finite sections suffices for both Whittaker criteria. -/
theorem kpThetaWhittakerCriteria_of_kFinite
    (h : KPThetaWhittakerCriteriaKFiniteStatement.{u}) : KPThetaWhittakerCriteriaStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
    ω l hω hl hexc χ hχ Λ hΛ Eis U hdom hmer θ hθ
  have hboth := h K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
    ω l hω hl hexc χ hχ Λ hΛ Eis U (fun ν hν f hf => hdom ν hν f hf.1)
    (fun f hf => hmer f hf.1) θ (fun f hf => hθ f hf.1)
  refine ⟨?_, hboth.2⟩
  intro hp ψ hψc hψK hψnt
  obtain ⟨f, hf, hW⟩ := hboth.1 hp ψ hψc hψK hψnt
  exact ⟨f, hf.1, hW⟩

end Langlands.KazhdanPatterson
